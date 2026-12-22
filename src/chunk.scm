;;
;; Transient chunks -- Chargueraud & Pottier, ICFP 2026, section 3.3,
;; Figures 11-13.
;;
;; A chunk is a pair of a support (a fixed-capacity circular buffer,
;; some of whose slots are occupied; see sek-support.scm) and a view
;; (a sub-range of the occupied region).  Several chunks may share one
;; support.  Two escape hatches let a support be updated in place even
;; though chunks behave persistently:
;;
;;   * a *monotonic* update fills a slot that lies outside the view of
;;     every chunk that points to the support, so no chunk can observe
;;     the change;
;;   * an *ownership* update writes into a chunk whose id matches the id
;;     of the ephemeral sequence performing the operation, which by the
;;     ownership invariant means the chunk is not shared (section 2.4).
;;
;; Ownership invariant: if a chunk is uniquely owned then its view
;; coincides with the occupied range of its support, and no other chunk
;; shares that support.
;;

;; ---------------------------------------------------------------- ownership

;; An ownership id is a freshly allocated record, compared with `eq?`;
;; #f means "owned by nobody", which is the state of every chunk
;; reachable from a persistent sequence.
(define-fast-record sek:owner-id (make-owner-id) owner-id?)

(define no-owner #f)

(define (fresh-id!) (make-owner-id))

;; ------------------------------------------------------------------- layout

;; A support: the vector of slots, and its occupied region, which starts
;; at head and holds size slots, taken modulo the capacity cap (the length
;; of data, kept here so that reading it costs one load).  The atomic
;; claims in sek-support.scm read and write these fields by position, so
;; the order of the fields must not change.
(define-fast-record sek:support
  (%make-support data head size cap)
  support?
  (data support-data)
  (head support-head set-support-head!)
  (size support-size set-support-size!)
  (cap support-cap))

(define (make-support data head size)
  (%make-support data head size (vector-length data)))

;; support : the underlying circular buffer
;; data    : the support's vector, cached so that a read costs one load
;; head, size : the view, a sub-range of the support's occupied region
;; weight  : the number of elements transitively held by the view
;; id      : ownership id, or #f
(define-fast-record sek:chunk
  (%make-chunk support data head size weight id)
  chunk?
  (support chunk-support)
  (data chunk-data)
  (head chunk-head set-chunk-head!)
  (size chunk-size set-chunk-size!)
  (weight chunk-weight set-chunk-weight!)
  (id chunk-id))

(define-inline (mk-chunk s head size weight id)
  (%make-chunk s (support-data s) head size weight id))

;; The value written into a slot that is logically empty.  It is an empty
;; chunk rather than a unique symbol, so that every slot of a support of
;; depth d > 0 holds a chunk, occupied or not.
(define none (mk-chunk (make-support (make-vector 0) 0 0) 0 0 0 #f))

(define-inline (wrap+ i k) (if (fx< i k) i (fx- i k)))
(define-inline (wrap- i k) (if (fx< i 0) (fx+ i k) i))

(define-inline (chunk-capacity c) (vector-length (chunk-data c)))
(define-inline (chunk-length c) (chunk-size c))
(define-inline (chunk-empty? c) (fx<= (chunk-size c) 0))
(define-inline (chunk-full? c) (fx= (chunk-size c) (chunk-capacity c)))
(define-inline (chunk-owned? c owner) (and owner (eq? (chunk-id c) owner)))

(define-inline (chunk-ref c i)
  (let* ((data (chunk-data c))
         (k (vector-length data)))
    (vector-ref data (wrap+ (fx+ (chunk-head c) i) k))))

(define (chunk-aligned? c)
  (let ((s (chunk-support c)))
    (and (fx= (chunk-head c) (support-head s))
         (fx= (chunk-size c) (support-size s)))))

(define (chunk-index->support-index c i)
  (wrap+ (fx+ (chunk-head c) i) (chunk-capacity c)))

;; The occupied region of a chunk wraps around at most once, so its items
;; form at most two contiguous runs of the support.  Returns the run that
;; holds item i: the support index where the run starts, its length, and
;; the index within the chunk of its first item.
(define (chunk-segment-at c i)
  (let* ((k (chunk-capacity c))
         (head (chunk-head c))
         (n (chunk-size c))
         (k1 (fxmin n (fx- k head))))
    (if (fx< i k1)
        (values head k1 0)
        (values 0 (fx- n k1) k1))))

(define (chunk-well-formed? c)
  (let* ((s (chunk-support c))
         (k (support-cap s)))
    (cond
     ((= k 0) (and (= (chunk-size c) 0) (= (support-size s) 0)))
     (else
      (and (eq? (chunk-data c) (support-data s))
           (<= 0 (chunk-size c) (support-size s) k)
           (< -1 (chunk-head c) k)
           (< -1 (support-head s) k)
           ;; the view lies inside the support's occupied region
           (or (= (chunk-size c) 0)
               (<= (+ (modulo (- (chunk-head c) (support-head s)) k)
                      (chunk-size c))
                   (support-size s))))))))

;; ------------------------------------------------------------------ measure

;; The weight of an item of depth d: elements weigh 1, deeper items are
;; chunks that carry their own weight.
(define (unit-measure x) 1)
(define (weight-measure c) (chunk-weight c))
(define (measure-at d) (if (fx= d 0) unit-measure weight-measure))

;; --------------------------------------------------------------- allocation

(define (make-chunk cap owner)
  (mk-chunk (make-support (make-vector cap none) 0 0) 0 0 0 owner))

;; The shared stand-in for a chunk that has never been pushed to (section
;; 3.6).  Its capacity is zero, so it is never pushed into; code replaces
;; it wholesale.
(define empty-chunk (mk-chunk (make-support (make-vector 0) 0 0) 0 0 0 #f))

(define (chunk-first c) (chunk-ref c 0))
(define (chunk-last c) (chunk-ref c (fx- (chunk-size c) 1)))

;; Copy the items of c in [start, start+len) into dst at position at: one
;; or two vector copies, since the occupied region wraps at most once.
(define (chunk-blit! c start len dst at)
  (let* ((data (chunk-data c))
         (k (vector-length data))
         (from (if (fx= k 0) 0 (wrap+ (fx+ (chunk-head c) start) k)))
         (run (fxmin len (fx- k from))))
    (vector-copy! dst at data from (fx+ from run))
    (when (fx< run len)
      (vector-copy! dst (fx+ at run) data 0 (fx- len run)))))

(define (chunk-of-vector v cap mw owner)
  (let* ((n (vector-length v))
         (data (make-vector cap none)))
    (vector-copy! data 0 v 0 n)
    (let ((w (if (eq? mw unit-measure)
                 n
                 (let loop ((i 0) (w 0))
                   (if (fx= i n) w (loop (fx+ i 1) (fx+ w (mw (vector-ref v i)))))))))
      (mk-chunk (make-support data 0 n) 0 n w owner))))

;; A chunk of len elements, element i being (proc i), in a support of
;; capacity cap.  Depth 0 only: every item weighs one.
(define (chunk-build cap len proc owner)
  (let ((data (make-vector cap none)))
    (do ((i 0 (fx+ i 1))) ((fx= i len))
      (vector-set! data i (proc i)))
    (mk-chunk (make-support data 0 len) 0 len len owner)))

;; Adopt v as a full support rather than copying it; the caller must not
;; keep a reference.  Depth 0 only.
(define (chunk-of-fresh-vector v owner)
  (let ((n (vector-length v)))
    (mk-chunk (make-support v 0 n) 0 n n owner)))

(define (chunk-of-list xs cap mw owner)
  (chunk-of-vector (list->vector xs) cap mw owner))

(define (chunk-singleton x w cap owner)
  (let ((data (make-vector cap none)))
    (vector-set! data 0 x)
    (mk-chunk (make-support data 0 1) 0 1 w owner)))

;; The sub-chunk holding items [start, start+len) of c, whose weight the
;; caller already knows.  A shared chunk yields a new view onto the same
;; support; a uniquely owned chunk is copied, because its owner may go on
;; to write into it in place, and because the ownership invariant
;; requires an owned chunk's view to coincide with its support's range.
(define (chunk-sub c start len w owner)
  (if (chunk-owned? c owner)
      (let ((data (make-vector (chunk-capacity c) none)))
        (chunk-blit! c start len data 0)
        (mk-chunk (make-support data 0 len) 0 len w owner))
      (mk-chunk (chunk-support c) (chunk-index->support-index c start) len w no-owner)))

;; The concatenation of two chunks, which must fit within one capacity.
(define (chunk-fuse a b owner)
  (let* ((na (chunk-size a))
         (nb (chunk-size b))
         (cap (fxmax (chunk-capacity a) (chunk-capacity b)))
         (data (make-vector cap none)))
    (chunk-blit! a 0 na data 0)
    (chunk-blit! b 0 nb data na)
    (mk-chunk (make-support data 0 (fx+ na nb)) 0 (fx+ na nb)
              (fx+ (chunk-weight a) (chunk-weight b)) owner)))

;; --------------------------------------------------------------------- push

;; In-place push into a uniquely-owned chunk: the view and the support's
;; range coincide, so extending both keeps them aligned.
(define (owned-push-back! c x w)
  (let ((s (chunk-support c))
        (k (chunk-capacity c)))
    (vector-set! (chunk-data c) (wrap+ (fx+ (chunk-head c) (chunk-size c)) k) x)
    (set-support-size! s (fx+ (support-size s) 1))
    (set-chunk-size! c (fx+ (chunk-size c) 1))
    (set-chunk-weight! c (fx+ (chunk-weight c) w))
    c))

(define (owned-push-front! c x w)
  (let* ((s (chunk-support c))
         (k (chunk-capacity c))
         (i (wrap- (fx- (chunk-head c) 1) k)))
    (vector-set! (chunk-data c) i x)
    (set-support-head! s i)
    (set-support-size! s (fx+ (support-size s) 1))
    (set-chunk-head! c i)
    (set-chunk-size! c (fx+ (chunk-size c) 1))
    (set-chunk-weight! c (fx+ (chunk-weight c) w))
    c))

;; Persistent push: either a monotonic in-place update of a slot that no
;; view covers, claimed atomically (see sek-support.scm), or a copy of
;; the view into a fresh support.
(define (persistent-push-back c x w owner)
  (let* ((s (chunk-support c))
         (n (chunk-size c))
         (slot (support-claim-back! s (chunk-head c) n)))
    (if slot
        (begin
          (vector-set! (chunk-data c) slot x)
          (mk-chunk s (chunk-head c) (fx+ n 1) (fx+ (chunk-weight c) w) (chunk-id c)))
        (let ((data (make-vector (chunk-capacity c) none)))
          (chunk-blit! c 0 n data 0)
          (vector-set! data n x)
          (mk-chunk (make-support data 0 (fx+ n 1)) 0 (fx+ n 1)
                    (fx+ (chunk-weight c) w) owner)))))

(define (persistent-push-front c x w owner)
  (let* ((s (chunk-support c))
         (n (chunk-size c))
         (slot (support-claim-front! s (chunk-head c))))
    (if slot
        (begin
          (vector-set! (chunk-data c) slot x)
          (mk-chunk s slot (fx+ n 1) (fx+ (chunk-weight c) w) (chunk-id c)))
        (let ((data (make-vector (chunk-capacity c) none)))
          (vector-set! data 0 x)
          (chunk-blit! c 0 n data 1)
          (mk-chunk (make-support data 0 (fx+ n 1)) 0 (fx+ n 1)
                    (fx+ (chunk-weight c) w) owner)))))

(define-inline (chunk-push-back c x w owner)
  (if (chunk-owned? c owner)
      (owned-push-back! c x w)
      (persistent-push-back c x w owner)))

(define-inline (chunk-push-front c x w owner)
  (if (chunk-owned? c owner)
      (owned-push-front! c x w)
      (persistent-push-front c x w owner)))

;; ---------------------------------------------------------------------- pop

;; In-place pops from a uniquely-owned chunk, returning the item removed;
;; w is its weight.  The view and the support's range shrink together.
(define-inline (owned-pop-back! c w)
  (let* ((n (chunk-size c))
         (k (chunk-capacity c))
         (j (wrap+ (fx+ (chunk-head c) (fx- n 1)) k))
         (data (chunk-data c))
         (x (vector-ref data j))
         (s (chunk-support c)))
    (when (overwrite-empty-slots?) (vector-set! data j none))
    (set-support-size! s (fx- (support-size s) 1))
    (set-chunk-size! c (fx- n 1))
    (set-chunk-weight! c (fx- (chunk-weight c) w))
    x))

(define-inline (owned-pop-front! c w)
  (let* ((k (chunk-capacity c))
         (j (chunk-head c))
         (h (wrap+ (fx+ j 1) k))
         (data (chunk-data c))
         (x (vector-ref data j))
         (s (chunk-support c)))
    (when (overwrite-empty-slots?) (vector-set! data j none))
    (set-support-head! s h)
    (set-support-size! s (fx- (support-size s) 1))
    (set-chunk-head! c h)
    (set-chunk-size! c (fx- (chunk-size c) 1))
    (set-chunk-weight! c (fx- (chunk-weight c) w))
    x))

;; Popping from a shared chunk merely shrinks the view (section 3.3); the
;; support is left alone, so other chunks that share it are unaffected.
;; Both return the item removed and the new chunk.
(define (chunk-pop-back c mw owner)
  (let* ((n (chunk-size c))
         (x (chunk-ref c (fx- n 1)))
         (w (mw x)))
    (cond
     ((chunk-owned? c owner)
      (let ((s (chunk-support c))
            (k (chunk-capacity c)))
        (when (overwrite-empty-slots?)
          (vector-set! (chunk-data c) (wrap+ (fx+ (chunk-head c) (fx- n 1)) k) none))
        (set-support-size! s (fx- (support-size s) 1))
        (set-chunk-size! c (fx- n 1))
        (set-chunk-weight! c (fx- (chunk-weight c) w))
        (values x c)))
     (else
      (values x (mk-chunk (chunk-support c) (chunk-head c) (fx- n 1)
                          (fx- (chunk-weight c) w) (chunk-id c)))))))

(define (chunk-pop-front c mw owner)
  (let* ((x (chunk-ref c 0))
         (w (mw x))
         (k (chunk-capacity c)))
    (cond
     ((chunk-owned? c owner)
      (let ((s (chunk-support c))
            (h (wrap+ (fx+ (chunk-head c) 1) k)))
        (when (overwrite-empty-slots?)
          (vector-set! (chunk-data c) (chunk-head c) none))
        (set-support-head! s h)
        (set-support-size! s (fx- (support-size s) 1))
        (set-chunk-head! c h)
        (set-chunk-size! c (fx- (chunk-size c) 1))
        (set-chunk-weight! c (fx- (chunk-weight c) w))
        (values x c)))
     (else
      (values x (mk-chunk (chunk-support c)
                          (wrap+ (fx+ (chunk-head c) 1) k)
                          (fx- (chunk-size c) 1)
                          (fx- (chunk-weight c) w)
                          (chunk-id c)))))))

;; ---------------------------------------------------------------------- set

;; A private copy of a chunk's store, and the head the copy uses.  When
;; the view covers the whole support a straight vector copy suffices.
(define (chunk-copy-store c)
  (if (chunk-aligned? c)
      (values (vector-copy (chunk-data c)) (chunk-head c))
      (let ((data (make-vector (chunk-capacity c) none)))
        (chunk-blit! c 0 (chunk-size c) data 0)
        (values data 0))))

;; Make the chunk uniquely owned by owner, copying it if it is shared.
;; Iterators use this before writing into a chunk's vector directly.
(define (chunk-own c owner)
  (if (chunk-owned? c owner)
      c
      (receive (data head) (chunk-copy-store c)
        (let ((n (chunk-size c)))
          (mk-chunk (make-support data head n) head n (chunk-weight c) owner)))))

;; Replace item i.  wold and wnew are the weights of the outgoing and
;; incoming items.
(define (chunk-set c i x wold wnew owner)
  (cond
   ((chunk-owned? c owner)
    (vector-set! (chunk-data c) (wrap+ (fx+ (chunk-head c) i) (chunk-capacity c)) x)
    (set-chunk-weight! c (fx+ (chunk-weight c) (fx- wnew wold)))
    c)
   ;; writing back what is already there changes nothing
   ((and (fx= wold wnew) (eq? x (chunk-ref c i))) c)
   (else
    (receive (data head) (chunk-copy-store c)
      (let ((n (chunk-size c)))
        (vector-set! data (wrap+ (fx+ head i) (chunk-capacity c)) x)
        (mk-chunk (make-support data head n) head n
                  (fx+ (chunk-weight c) (fx- wnew wold)) owner))))))

;; ----------------------------------------------------------- get-from-chunk

;; Section 3.2's get-from-chunk.  c holds items of depth d; i is an
;; element index into the sequence that c denotes.  Returns the position
;; of the item that holds index i, and the index of that element relative
;; to the item.  A *packed* chunk, all of whose items have maximal
;; weight, is indexed by a shift or a division; otherwise the chunk is
;; scanned from item q0, whose weight offset within the chunk is acc0.
(define (chunk-item-at/from c i d q0 acc0)
  (define (scan)
    (let ((n (chunk-size c)))
      (let loop ((q q0) (acc acc0))
        ;; while the weights are right the item is found before q reaches
        ;; n; a broken structure must not make this loop forever
        (when (fx>= q n) (inconsistent-structure))
        (let ((w (chunk-weight (chunk-ref c q))))
          (if (fx< i (fx+ acc w))
              (values q (fx- i acc))
              (loop (fx+ q 1) (fx+ acc w)))))))
  (if (fx= d 0)
      (values i 0)
      (let ((sh (packed-item-shift d))
            (n (chunk-size c)))
        (if sh
            (if (fx= (chunk-weight c) (fxshl n sh))
                (values (fxshr i sh) (fxand i (fx- (fxshl 1 sh) 1)))
                (scan))
            (let ((mw (packed-item-weight d)))
              (if (and mw (fx= (chunk-weight c) (fx* n mw)))
                  (values (fx/ i mw) (fxrem i mw))
                  (scan)))))))

(define (chunk-item-at c i d)
  (chunk-item-at/from c i d 0 0))

;; Descend from a chunk of depth d items to the element at index i.
(define (chunk-ref-atomic c i d)
  (if (fx= d 0)
      (chunk-ref c i)
      (receive (q j) (chunk-item-at c i d)
        (chunk-ref-atomic (chunk-ref c q) j (fx- d 1)))))

;; The same descent, taking ownership of every chunk along the way down
;; to the depth-0 chunk that holds element i.
(define (chunk-own-atomic c i d owner)
  (if (fx= d 0)
      (chunk-own c owner)
      (receive (q j) (chunk-item-at c i d)
        (let* ((inner (chunk-ref c q))
               (inner* (chunk-own-atomic inner j (fx- d 1) owner))
               (c* (chunk-own c owner)))
          (if (eq? inner inner*)
              c*
              (chunk-set c* q inner* (chunk-weight inner) (chunk-weight inner*) owner))))))

(define (chunk-set-atomic c i x d owner)
  (if (fx= d 0)
      (chunk-set c i x 1 1 owner)
      (receive (q j) (chunk-item-at c i d)
        (let* ((inner (chunk-ref c q))
               (inner* (chunk-set-atomic inner j x (fx- d 1) owner)))
          (if (eq? inner inner*)
              c
              (chunk-set c q inner* (chunk-weight inner) (chunk-weight inner*) owner))))))
