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

;; ---------------------------------------------------------- vector storage

;; Copying the vectors that hold a chunk's items.
;;
;; `vector-copy!` is a loop that calls the write barrier for every slot
;; that holds a pointer, after a range check on each argument.  A chunk
;; is copied on most persistent updates, so the library copies in C,
;; through the foreign function interface.
;;
;; The write barrier records a store into an object outside the nursery
;; that points into it, so that the next minor collection can find the
;; target.  A store into an object that is itself in the nursery needs no
;; record, since the collection traces it anyway.  A freshly allocated
;; vector is in the nursery unless the allocation itself had to collect
;; first, so the copy is one `memmove` in the usual case, and a loop
;; through the barrier otherwise.  The runtime's own barrier makes the
;; same test.

(foreign-declare #<<EOF
static C_word sek_blit(C_word dst, C_word at, C_word src, C_word from, C_word n)
{
  C_word *d = &C_block_item(dst, C_unfix(at));
  C_word *s = &C_block_item(src, C_unfix(from));
  C_word k = C_unfix(n), i;
  if(k <= 0) return C_SCHEME_UNDEFINED;
  if(C_in_stackp(dst)) memmove(d, s, (size_t)k * sizeof(C_word));
  else if(d < s) for(i = 0; i < k; ++i) C_mutate(d + i, s[i]);
  else for(i = k; i-- > 0; ) C_mutate(d + i, s[i]);
  return C_SCHEME_UNDEFINED;
}
EOF
)

;; Copy n slots of src, starting at from, into dst at position at.  The
;; ranges must lie within the vectors; they may overlap.  The arguments
;; are passed to C as they are: the positions and the count must be
;; fixnums, which the callers guarantee.
(define-inline (blit! dst at src from n)
  ((foreign-lambda* void ((scheme-object dst) (scheme-object at)
                          (scheme-object src) (scheme-object from)
                          (scheme-object n))
     "sek_blit(dst, at, src, from, n);")
   dst at src from n))

;; The slots [start, end) of v, as a fresh vector.
(define (vector-slice v start end)
  (let* ((n (fx- end start))
         (r (make-vector n #f)))
    (blit! r 0 v start n)
    r))

;; v followed by x, and x followed by v.
(define (vector-snoc v x)
  (let* ((n (vector-length v))
         (r (make-vector (fx+ n 1) x)))
    (blit! r 0 v 0 n)
    r))

(define (vector-cons x v)
  (let* ((n (vector-length v))
         (r (make-vector (fx+ n 1) x)))
    (blit! r 1 v 0 n)
    r))

(define (vector-concat a b)
  (let* ((na (vector-length a))
         (nb (vector-length b))
         (r (make-vector (fx+ na nb) #f)))
    (blit! r 0 a 0 na)
    (blit! r na b 0 nb)
    r))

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

;; Item i of the view, which must be in range; the slot index wraps into
;; [0, capacity).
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

(define-inline (chunk-first c) (chunk-ref c 0))
(define-inline (chunk-last c) (chunk-ref c (fx- (chunk-size c) 1)))

;; Copy the items of c in [start, start+len) into dst at position at: one
;; or two vector copies, since the occupied region wraps at most once.  A
;; range that starts past the end of the vector has wrapped already and
;; is contiguous; so is any range of a chunk of capacity zero, which is
;; empty.
(define (chunk-blit! c start len dst at)
  (let* ((data (chunk-data c))
         (k (vector-length data))
         (from (fx+ (chunk-head c) start)))
    (if (fx< from k)
        (let ((run (fxmin len (fx- k from))))
          (blit! dst at data from run)
          (blit! dst (fx+ at run) data 0 (fx- len run)))
        (blit! dst at data (fx- from k) len))))

(define (chunk-of-vector v cap mw owner)
  (let* ((n (vector-length v))
         (data (make-vector cap none)))
    (blit! data 0 v 0 n)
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

;; The chunk without its last or first item, whose weight is w.  An owned
;; chunk shrinks in place and is returned; popping from a shared chunk
;; merely shrinks the view (section 3.3) and leaves the support alone, so
;; other chunks that share it are unaffected.  The caller reads the item
;; first: once an owned chunk has shrunk, its slot may be overwritten.
;;
;; These and the other internal operations return one value.  CHICKEN
;; returns multiple values through the runtime, with a closure for the
;; receiving continuation, which costs more than most of these operations
;; themselves; two values are returned only at the public interface.
(define (chunk-drop-back c w owner)
  (if (chunk-owned? c owner)
      (begin (owned-pop-back! c w) c)
      (mk-chunk (chunk-support c) (chunk-head c) (fx- (chunk-size c) 1)
                (fx- (chunk-weight c) w) (chunk-id c))))

(define (chunk-drop-front c w owner)
  (if (chunk-owned? c owner)
      (begin (owned-pop-front! c w) c)
      (mk-chunk (chunk-support c)
                (wrap+ (fx+ (chunk-head c) 1) (chunk-capacity c))
                (fx- (chunk-size c) 1)
                (fx- (chunk-weight c) w)
                (chunk-id c))))

;; The weight of an item of depth d.
(define-inline (item-weight x d) (if (fx= d 0) 1 (chunk-weight x)))

;; ---------------------------------------------------------------------- set

;; A private copy of a chunk's store: a fresh vector of the same capacity
;; that holds the items of the view in the same slots, so that the copy
;; keeps the chunk's head, and every other slot empty.
(define (chunk-copy-view c)
  (let* ((src (chunk-data c))
         (k (vector-length src))
         (head (chunk-head c))
         (n (chunk-size c))
         (run (fxmin n (fx- k head)))
         (data (make-vector k none)))
    (blit! data head src head run)
    (when (fx< run n)
      (blit! data 0 src 0 (fx- n run)))
    data))

;; Make the chunk uniquely owned by owner, copying it if it is shared.
;; Iterators use this before writing into a chunk's vector directly.
(define (chunk-own c owner)
  (if (chunk-owned? c owner)
      c
      (let ((data (chunk-copy-view c))
            (head (chunk-head c))
            (n (chunk-size c)))
        (mk-chunk (make-support data head n) head n (chunk-weight c) owner))))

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
    (let ((data (chunk-copy-view c))
          (head (chunk-head c))
          (n (chunk-size c)))
      (vector-set! data (wrap+ (fx+ head i) (chunk-capacity c)) x)
      (mk-chunk (make-support data head n) head n
                (fx+ (chunk-weight c) (fx- wnew wold)) owner)))))

;; ----------------------------------------------------------- get-from-chunk

;; Section 3.2's get-from-chunk.  c holds items of depth d; i is an
;; element index into the sequence that c denotes.  Returns the position
;; of the item that holds index i, and the index of that element relative
;; to the item.  A *packed* chunk, all of whose items have maximal
;; weight, is indexed by a shift or a division; otherwise the chunk is
;; scanned from item q0, whose weight offset within the chunk is acc0.
;; The two results are returned as two values.  The iterator uses this
;; form, which can resume a scan where the last one stopped; the tree
;; operations use let-item-at, below, which returns none.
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

;; The same search without multiple values: binds q and j in body.  A
;; packed chunk is indexed inline; any other chunk is scanned, and only
;; then is a pair allocated to carry the two results.  The body is a
;; local procedure that every case calls in tail position: a conditional
;; whose value is bound by `let` becomes a separate continuation in
;; CHICKEN, and the search would otherwise pay for several.
(define-syntax let-item-at
  (syntax-rules ()
    ((_ (q j) (c i d) body ...)
     (let ((%c c)
           (%i i)
           (%d d)
           (%k (lambda (q j) body ...)))
       (if (fx= %d 0)
           (%k %i 0)
           (let ((mw (packed-weight-or-0 %d)))
             (if (fx= (chunk-weight %c) (fx* (chunk-size %c) mw))
                 (let ((sh (packed-shift-or-neg %d)))
                   (if (fx>= sh 0)
                       (%k (fxshr %i sh) (fxand %i (fx- mw 1)))
                       (%k (fx/ %i mw) (fxrem %i mw))))
                 (let ((qj (chunk-scan %c %i)))
                   (%k (car qj) (cdr qj))))))))))

;; The item of c that holds element i, and the index of the element in
;; it, as a pair, found by adding up the weights of the items.
(define (chunk-scan c i)
  (let ((n (chunk-size c)))
    (let loop ((q 0) (acc 0))
      ;; while the weights are right the item is found before q reaches
      ;; n; a broken structure must not make this loop forever
      (when (fx>= q n) (inconsistent-structure))
      (let ((w (chunk-weight (chunk-ref c q))))
        (if (fx< i (fx+ acc w))
            (cons q (fx- i acc))
            (loop (fx+ q 1) (fx+ acc w)))))))

;; Descend from a chunk of depth d items to the element at index i.
(define (chunk-ref-atomic c i d)
  (if (fx= d 0)
      (chunk-ref c i)
      (let-item-at (q j) (c i d)
        (chunk-ref-atomic (chunk-ref c q) j (fx- d 1)))))

;; The same descent, taking ownership of every chunk along the way down
;; to the depth-0 chunk that holds element i.
(define (chunk-own-atomic c i d owner)
  (if (fx= d 0)
      (chunk-own c owner)
      (let-item-at (q j) (c i d)
        (let* ((inner (chunk-ref c q))
               (inner* (chunk-own-atomic inner j (fx- d 1) owner))
               (c* (chunk-own c owner)))
          (if (eq? inner inner*)
              c*
              (chunk-set c* q inner* (chunk-weight inner) (chunk-weight inner*) owner))))))

(define (chunk-set-atomic c i x d owner)
  (if (fx= d 0)
      (chunk-set c i x 1 1 owner)
      (let-item-at (q j) (c i d)
        (let* ((inner (chunk-ref c q))
               (inner* (chunk-set-atomic inner j x (fx- d 1) owner)))
          (if (eq? inner inner*)
              c
              (chunk-set c q inner* (chunk-weight inner) (chunk-weight inner*) owner))))))
