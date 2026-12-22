;;
;; First-class iterators -- the OCaml library's `Iterator` module, whose
;; design the paper omits for space (section 5.4).
;;
;; The logical model is an integer index in [-1, n], where -1 and n are
;; two sentinel positions, one at each end, and the indices in [0, n)
;; designate the elements.  An iterator moves one element at a time in
;; either direction, or jumps to an arbitrary index.
;;
;; `move` is O(1) as long as the iterator stays inside one segment.  A
;; cursor therefore caches the segment it is sitting on -- the backing
;; vector plus the bounds of the contiguous run of slots that holds the
;; current element -- so the common step is one increment and a
;; comparison.  Crossing a segment, a chunk or a level costs more, but
;; happens only once every K elements.
;;
;; A cursor's position in the tree is its `path`:
;;   'sf, 'sb    at the front or back sentinel
;;   'front      inside the front chunk of this level
;;   'ifront     inside the inner front chunk (top level of an esek only)
;;   'iback      inside the inner back chunk (likewise)
;;   'back       inside the back chunk
;;   'short      inside the vector of a short persistent sequence
;;   a cursor    inside the middle sequence, at the chunk that cursor
;;               designates (one level deeper)
;;
;; A level is thus up to five regions, in order: front, inner front,
;; middle, inner back, back.  The cursor walks an ephemeral sequence's
;; inner chunks where they are, so creating an iterator does not change
;; the sequence.  Any update to an ephemeral sequence invalidates every
;; live iterator on it, and using an invalidated iterator raises.
;;

;; ------------------------------------------------------------------ cursors

;; A cursor over the items of one level of the tree.  At depth 0 the items
;; are elements; deeper down they are chunks, and every index is a weight
;; index -- the number of elements to the left.
(define-fast-record sek:cursor
  (make-cur depth wt front ifront middle iback back sv path chunk support
            icur ishd istl ishd-sch w wbase)
  cur?
  (depth cur-depth)
  (wt cur-wt set-cur-wt!)
  (front cur-front set-cur-front!)
  (ifront cur-ifront set-cur-ifront!)      ; #f below the top level
  (middle cur-middle set-cur-middle!)
  (iback cur-iback set-cur-iback!)         ; #f below the top level
  (back cur-back set-cur-back!)
  (sv cur-sv set-cur-sv!)                  ; the vector of a short sequence, or #f
  (path cur-path set-cur-path!)
  (chunk cur-chunk set-cur-chunk!)
  (support cur-support set-cur-support!)
  (icur cur-icur set-cur-icur!)
  (ishd cur-ishd set-cur-ishd!)
  (istl cur-istl set-cur-istl!)
  (ishd-sch cur-ishd-sch set-cur-ishd-sch!)
  ;; at depth 0, the weight index of the head of the current segment;
  ;; deeper down, the weight index of the current item
  (w cur-w set-cur-w!)
  ;; the weight index of the first item of the current chunk
  (wbase cur-wbase set-cur-wbase!))

(define empty-support (make-vector 0))

(define-inline (cur-finished? c)
  (let ((p (cur-path c))) (or (eq? p 'sf) (eq? p 'sb))))

;; The weight index of the current position.
(define (cur-index c)
  (if (fx= (cur-depth c) 0)
      (fx+ (cur-w c) (fx- (cur-icur c) (cur-ishd c)))
      (cur-w c)))

;; Correct code never reads at a sentinel, but a broken structure can
;; send a cursor there; vector-ref checks the index in any case.
(define-inline (cur-get c)
  (vector-ref (cur-support c) (cur-icur c)))

(define (cur-item-weight c)
  (if (fx= (cur-depth c) 0) 1 (chunk-weight (cur-get c))))

;; ------------------------------------------------------------- construction

(define (blank-cur depth wt front ifront middle iback back sv)
  (make-cur depth wt front ifront middle iback back sv 'sf #f empty-support 0 0 0 0 -1 0))

(define (cur-of-tree t depth)
  (if t
      (blank-cur depth (lvl-weight t) (lvl-front t) #f (lvl-middle t) #f (lvl-back t) #f)
      (blank-cur depth 0 #f #f #f #f #f #f)))

(define (cur-copy c)
  (let ((p (cur-path c)))
    (make-cur (cur-depth c) (cur-wt c) (cur-front c) (cur-ifront c) (cur-middle c)
              (cur-iback c) (cur-back c) (cur-sv c)
              (if (cur? p) (cur-copy p) p)
              (cur-chunk c) (cur-support c) (cur-icur c) (cur-ishd c) (cur-istl c)
              (cur-ishd-sch c) (cur-w c) (cur-wbase c))))

;; -------------------------------------------------------------- positioning

(define (goto-sentinel! c which)
  (set-cur-path! c which)
  (set-cur-chunk! c #f)
  (set-cur-support! c empty-support)
  (set-cur-icur! c 0)
  (set-cur-ishd! c 0)
  (set-cur-istl! c 0)
  (set-cur-ishd-sch! c 0)
  (set-cur-w! c (if (eq? which 'sf) -1 (cur-wt c))))

;; Install the segment of chunk ch, the current chunk, that covers item i;
;; wcur is the weight index of that item within the level.
(define (install-in-chunk! c ch i wcur)
  (receive (start len shd) (chunk-segment-at ch i)
    (let ((offset (fx- i shd)))
      ;; the loops that walk the run rely on it lying inside the vector,
      ;; and a traversal by segments on it holding the item
      (unless (and (fx<= 0 start) (fx<= 0 offset) (fx< offset len)
                   (fx<= (fx+ start len) (vector-length (chunk-data ch))))
        (inconsistent-structure))
      (set-cur-support! c (chunk-data ch))
      (set-cur-ishd! c start)
      (set-cur-istl! c (fx+ start len))
      (set-cur-icur! c (fx+ start offset))
      (set-cur-ishd-sch! c shd)
      (set-cur-w! c (if (fx= (cur-depth c) 0) (fx- wcur offset) wcur)))))

;; base is the weight index of the chunk's first item within this level.
(define (install-chunk! c path ch i wcur base)
  (set-cur-path! c path)
  (set-cur-chunk! c ch)
  (set-cur-wbase! c base)
  (install-in-chunk! c ch i wcur))

;; The index of the current item within its chunk.
(define (icur-sch c)
  (fx+ (cur-ishd-sch c) (fx- (cur-icur c) (cur-ishd c))))

(define (weight-of ch) (if ch (chunk-weight ch) 0))

;; The weight index at which region r starts: 0 front, 1 inner front,
;; 2 middle, 3 inner back, 4 back.
(define (region-base c r)
  (let* ((b1 (weight-of (cur-front c)))
         (b2 (fx+ b1 (weight-of (cur-ifront c)))))
    (case r
      ((0) 0)
      ((1) b1)
      ((2) b2)
      (else
       (let ((b3 (fx+ b2 (pt-weight (cur-middle c)))))
         (if (fx= r 3) b3 (fx+ b3 (weight-of (cur-iback c)))))))))

(define (region-of-path p)
  (case p
    ((front) 0)
    ((ifront) 1)
    ((iback) 3)
    (else 4)))

;; --------------------------------------------------------------------- move

(define (cur-move! c dir)
  (if (eq? dir 'forward)
      (let ((i (fx+ (cur-icur c) 1)))
        (if (fx< i (cur-istl c))
            (begin
              (unless (fx= (cur-depth c) 0)
                (set-cur-w! c (fx+ (cur-w c) (cur-item-weight c))))
              (set-cur-icur! c i))
            (move-next-segment! c dir)))
      (let ((i (cur-icur c)))
        (if (fx> i (cur-ishd c))
            (begin
              (set-cur-icur! c (fx- i 1))
              (unless (fx= (cur-depth c) 0)
                (set-cur-w! c (fx- (cur-w c) (cur-item-weight c)))))
            (move-next-segment! c dir)))))

;; A chunk holds at most two segments; if the other one is where we are
;; headed, stay in the chunk.
(define (move-next-segment! c dir)
  (let ((ch (cur-chunk c)))
    (if (not ch)
        (move-next-chunk! c dir)
        (let ((i (if (eq? dir 'forward) (fx+ (icur-sch c) 1) (fx- (icur-sch c) 1))))
          (if (and (fx>= i 0) (fx< i (chunk-length ch)))
              (let ((w (if (eq? dir 'forward)
                           (fx+ (cur-index c) (cur-item-weight c))
                           (fx- (cur-index c)
                                (if (fx= (cur-depth c) 0) 1 (chunk-weight (chunk-ref ch i)))))))
                (install-in-chunk! c ch i w))
              (move-next-chunk! c dir))))))

(define (finish! c dir)
  (goto-sentinel! c (if (eq? dir 'forward) 'sb 'sf)))

;; Focus the first item of ch (going forward) or its last (going
;; backward); base is the weight index of ch's first item in the level.
(define (enter-chunk! c dir path ch base)
  (let* ((n (chunk-length ch))
         (i (if (eq? dir 'forward) 0 (fx- n 1)))
         (w (if (eq? dir 'forward)
                base
                (fx- (fx+ base (chunk-weight ch))
                     (if (fx= (cur-depth c) 0) 1 (chunk-weight (chunk-ref ch i)))))))
    (install-chunk! c path ch i w base)))

;; Enter the middle sequence, or continue there, at the chunk that the
;; deeper cursor mi designates.
(define (enter-middle! c dir mi)
  (enter-chunk! c dir mi (cur-get mi) (fx+ (region-base c 2) (cur-index mi))))

(define (fresh-middle-cursor c m dir)
  (let ((mi (cur-of-tree m (fx+ (cur-depth c) 1))))
    (goto-sentinel! mi (if (eq? dir 'forward) 'sf 'sb))
    (cur-move! mi dir)
    mi))

;; Enter the first nonempty region at or after position k in the
;; traversal order: the regions' numbering going forward, its reverse
;; going backward.  Skipping empty regions explicitly means the cursor
;; does not depend on invariant 1 holding at the root, which it need not
;; for an ephemeral sequence.
(define (enter-region! c dir k)
  (let ((fwd? (eq? dir 'forward))
        (nonempty (lambda (ch) (and ch (not (chunk-empty? ch)) ch))))
    (let try ((k k))
      (if (> k 4)
          (finish! c dir)
          (case (if fwd? k (- 4 k))
            ((0) (let ((f (nonempty (cur-front c))))
                   (if f (enter-chunk! c dir 'front f 0) (try (+ k 1)))))
            ((1) (let ((fi (nonempty (cur-ifront c))))
                   (if fi (enter-chunk! c dir 'ifront fi (region-base c 1)) (try (+ k 1)))))
            ((2) (let ((m (cur-middle c)))
                   (if m
                       (enter-middle! c dir (fresh-middle-cursor c m dir))
                       (try (+ k 1)))))
            ((3) (let ((bi (nonempty (cur-iback c))))
                   (if bi (enter-chunk! c dir 'iback bi (region-base c 3)) (try (+ k 1)))))
            (else (let ((b (nonempty (cur-back c))))
                    (if b (enter-chunk! c dir 'back b (region-base c 4)) (try (+ k 1))))))))))

(define (install-short! c v i)
  (set-cur-path! c 'short)
  (set-cur-chunk! c #f)
  (set-cur-support! c v)
  (set-cur-ishd! c 0)
  (set-cur-istl! c (vector-length v))
  (set-cur-icur! c i)
  (set-cur-ishd-sch! c 0)
  (set-cur-w! c 0))

(define (enter-short! c dir v)
  (if (fx= (vector-length v) 0)
      (finish! c dir)
      (install-short! c v (if (eq? dir 'forward) 0 (fx- (vector-length v) 1)))))

(define (move-next-chunk! c dir)
  (let ((p (cur-path c)))
    (cond
     ((eq? p 'short) (finish! c dir))
     ((or (eq? p 'sf) (eq? p 'sb))
      (unless (eq? (eq? p 'sf) (eq? dir 'forward))
        (sek-argument-error 'sek-iter-move! "cannot move past the sentinel"))
      (let ((v (cur-sv c)))
        (if v (enter-short! c dir v) (enter-region! c dir 0))))
     ((symbol? p)
      ;; leaving a chunk region continues with the next region in the
      ;; direction of travel; past the last one lies the sentinel
      (let ((r (region-of-path p)))
        (enter-region! c dir (if (eq? dir 'forward) (+ r 1) (- 5 r)))))
     (else
      ;; inside the middle sequence: step the deeper cursor; after it the
      ;; next region is at position 3 of the traversal order either way
      (cur-move! p dir)
      (if (cur-finished? p)
          (enter-region! c dir 3)
          (enter-middle! c dir p))))))

;; ------------------------------------------------------------ random access

(define (cur-reach! c target)
  (cond
   ((< target 0) (goto-sentinel! c 'sf))
   ((>= target (cur-wt c)) (goto-sentinel! c 'sb))
   ((cur-sv c) => (lambda (v) (install-short! c v target)))
   ;; still inside the run of storage the cursor is on: one write
   ((and (fx= (cur-depth c) 0)
         (not (cur-finished? c))
         (let ((off (fx- target (cur-w c))))
           (and (fx>= off 0)
                (fx< off (fx- (cur-istl c) (cur-ishd c)))
                (begin (set-cur-icur! c (fx+ (cur-ishd c) off)) #t))))
    (void))
   (else
    ;; still inside the chunk the cursor is on: move within it instead of
    ;; descending from the root
    (let ((ch (cur-chunk c))
          (base (cur-wbase c)))
      (if (and ch (fx>= target base) (fx< target (fx+ base (chunk-weight ch))))
          (let* ((off (fx- target base))
                 (cur-off (fx- (cur-index c) base)))
            (receive (q j) (if (fx>= off cur-off)
                               (chunk-item-at/from ch off (cur-depth c) (icur-sch c) cur-off)
                               (chunk-item-at ch off (cur-depth c)))
              (install-in-chunk! c ch q (fx- target j))))
          (reach-inside! c target))))))

;; Descend to the item that covers weight index target, as `get` does on
;; the tree itself.
(define (reach-inside! c target)
  (let* ((d (cur-depth c))
         (m (cur-middle c))
         (b1 (region-base c 1))
         (b2 (region-base c 2))
         (b3 (fx+ b2 (pt-weight m)))
         (b4 (fx+ b3 (weight-of (cur-iback c))))
         (in-chunk! (lambda (path ch base)
                      (unless ch (inconsistent-structure))
                      (receive (q j) (chunk-item-at ch (fx- target base) d)
                        (install-chunk! c path ch q (fx- target j) base)))))
    (cond
     ((fx< target b1) (in-chunk! 'front (cur-front c) 0))
     ((fx< target b2) (in-chunk! 'ifront (cur-ifront c) b1))
     ((fx< target b3)
      (let* ((p (cur-path c))
             (mi (if (cur? p) p (cur-of-tree m (fx+ d 1))))
             (t2 (fx- target b2)))
        (cur-reach! mi t2)
        (let* ((ch (cur-get mi))
               (j (fx- t2 (cur-index mi))))
          (receive (q j2) (chunk-item-at ch j d)
            (install-chunk! c mi ch q (fx- target j2) (fx+ b2 (cur-index mi)))))))
     ((fx< target b4) (in-chunk! 'iback (cur-iback c) b3))
     (else (in-chunk! 'back (cur-back c) b4)))))

(define (cur-jump! c dir n)
  (unless (= n 0)
    (let* ((delta (if (eq? dir 'forward) n (- n)))
           (i (+ (cur-icur c) delta)))
      (if (and (not (cur-finished? c)) (>= i (cur-ishd c)) (< i (cur-istl c)))
          (set-cur-icur! c i)
          (cur-reach! c (+ (cur-index c) delta))))))

;; The run of slots from the current position to the end of the segment,
;; in the given direction.
(define (cur-segment c dir)
  (if (eq? dir 'forward)
      (make-segment (cur-support c) (cur-icur c) (fx- (cur-istl c) (cur-icur c)))
      (make-segment (cur-support c) (cur-ishd c) (fx+ (fx- (cur-icur c) (cur-ishd c)) 1))))

;; ------------------------------------------------------- the public iterator

;; kind is 'p or 'e; birth is the version the iterator was born at, for an
;; ephemeral sequence.
(define-record-type sek-iterator-type
  (make-siter seq kind birth cursor)
  sek-iter?
  (seq siter-seq)
  (kind siter-kind)
  (birth siter-birth set-siter-birth!)
  (cursor siter-cursor))

(define-inline (check-iter who v)
  (unless (sek-iter? v) (sek-type-error who "sek-iter" v)))

(define-inline (check-sek who v)
  (unless (or (psek? v) (esek? v)) (sek-type-error who "psek or esek" v)))

(define (make-cursor s)
  (if (psek? s)
      (let ((r (psek-rep s)))
        (cond
         ((not r) (blank-cur 0 0 #f #f #f #f #f #f))
         ((rep-short? r) (blank-cur 0 (vector-length r) #f #f #f #f #f r))
         (else (cur-of-tree r 0))))
      (blank-cur 0 (%esek-length s) (esek-front s) (esek-ifront s) (esek-middle s)
                 (esek-iback s) (esek-back s) #f)))

;; Refresh a cursor from its sequence, discarding any position.
(define (reload! it)
  (let ((c (siter-cursor it))
        (fresh (make-cursor (siter-seq it))))
    (set-cur-wt! c (cur-wt fresh))
    (set-cur-front! c (cur-front fresh))
    (set-cur-ifront! c (cur-ifront fresh))
    (set-cur-middle! c (cur-middle fresh))
    (set-cur-iback! c (cur-iback fresh))
    (set-cur-back! c (cur-back fresh))
    (set-cur-sv! c (cur-sv fresh))
    (goto-sentinel! c 'sf)))

;; An iterator at the front ('front) or back ('back) sentinel.
(define (sek-iterator-at-sentinel s #!optional (side 'front))
  (check-sek 'sek-iterator s)
  (check-side 'sek-iterator side)
  (let ((c (make-cursor s)))
    (goto-sentinel! c (if (eq? side 'front) 'sf 'sb))
    (if (psek? s)
        (make-siter s 'p #f c)
        (make-siter s 'e (esek-iterator-born! s) c))))

;; An iterator on the first element (dir 'forward) or the last (dir
;; 'backward).  On an empty sequence it starts out finished.
(define (sek-iterator/dir s dir)
  (let ((it (sek-iterator-at-sentinel s (if (eq? dir 'forward) 'front 'back))))
    (cur-move! (siter-cursor it) dir)
    it))

;; The constructor the library exports: an iterator at index i, where -1
;; and the length are the two sentinels.  Starting at either end costs
;; O(1); anywhere else, a descent from the root.
(define (sek-iterator s #!optional (i 0))
  (check-sek 'sek-iterator s)
  (let ((n (if (psek? s) (psek-length s) (%esek-length s))))
    (unless (exact-integer? i) (sek-type-error 'sek-iterator "exact integer" i))
    (unless (<= -1 i n) (sek-bounds-error 'sek-iterator "index out of range" i n))
    (cond
     ((= i 0) (sek-iterator/dir s 'forward))
     ((= i (- n 1)) (sek-iterator/dir s 'backward))
     (else
      (let ((it (sek-iterator-at-sentinel s 'front)))
        (cur-reach! (siter-cursor it) i)
        it)))))

(define (iter-valid? it)
  (or (eq? (siter-kind it) 'p)
      (esek-iterator-valid? (siter-seq it) (siter-birth it))))

(define (sek-iter-valid? it)
  (check-iter 'sek-iter-valid? it)
  (iter-valid? it))

(define (check-valid! it who)
  (check-iter who it)
  (unless (iter-valid? it)
    (sek-argument-error who "iterator was invalidated by an update to its sequence")))

(define (sek-iter-sequence it)
  (check-iter 'sek-iter-sequence it)
  (siter-seq it))

(define (sek-iter-length it)
  (check-iter 'sek-iter-length it)
  (cur-wt (siter-cursor it)))

(define (sek-iter-index it)
  (check-valid! it 'sek-iter-index)
  (cur-index (siter-cursor it)))

(define (sek-iter-finished? it)
  (check-valid! it 'sek-iter-finished?)
  (cur-finished? (siter-cursor it)))

(define (sek-iter-copy it)
  (check-valid! it 'sek-iter-copy)
  (make-siter (siter-seq it) (siter-kind it) (siter-birth it) (cur-copy (siter-cursor it))))

;; Put the iterator back where a freshly created one would be; for an
;; ephemeral sequence this also makes an invalidated iterator usable.
(define (sek-iter-reset! it #!optional (dir 'forward))
  (check-iter 'sek-iter-reset! it)
  (when (eq? (siter-kind it) 'e)
    (set-siter-birth! it (esek-iterator-born! (siter-seq it))))
  (reload! it)
  (unless (eq? dir 'sentinel)
    (goto-sentinel! (siter-cursor it) (if (eq? dir 'forward) 'sf 'sb))
    (cur-move! (siter-cursor it) dir)))

(define (sek-iter-get it)
  (check-valid! it 'sek-iter-get)
  (let ((c (siter-cursor it)))
    (when (cur-finished? c)
      (sek-argument-error 'sek-iter-get "iterator is at a sentinel"))
    (cur-get c)))

(define (sek-iter-move! it #!optional (dir 'forward))
  (check-valid! it 'sek-iter-move!)
  (check-direction 'sek-iter-move! dir)
  (cur-move! (siter-cursor it) dir))

(define (sek-iter-get-and-move! it #!optional (dir 'forward))
  (let ((x (sek-iter-get it)))
    (cur-move! (siter-cursor it) dir)
    x))

(define (sek-iter-jump! it dir n)
  (check-valid! it 'sek-iter-jump!)
  (unless (natural? n) (sek-type-error 'sek-iter-jump! "exact nonnegative integer" n))
  (let* ((c (siter-cursor it))
         (target (+ (cur-index c) (if (eq? dir 'forward) n (- n)))))
    (unless (<= -1 target (cur-wt c))
      (sek-bounds-error 'sek-iter-jump! "jump lands outside the sequence" target (cur-wt c)))
    (cur-jump! c dir n)))

(define (sek-iter-reach! it i)
  (check-valid! it 'sek-iter-reach!)
  (let ((c (siter-cursor it)))
    (unless (exact-integer? i) (sek-type-error 'sek-iter-reach! "exact integer" i))
    (unless (<= -1 i (cur-wt c))
      (sek-bounds-error 'sek-iter-reach! "index outside the sequence" i (cur-wt c)))
    (cur-reach! c i)))

;; The elements from the current position to the end of the underlying
;; run, as a segment.
(define (sek-iter-segment it dir)
  (check-valid! it 'sek-iter-segment)
  (let ((c (siter-cursor it)))
    (when (cur-finished? c)
      (sek-argument-error 'sek-iter-segment "iterator is at a sentinel"))
    (cur-segment c dir)))

(define (sek-iter-segment-and-jump! it dir)
  (let ((s (sek-iter-segment it dir)))
    (cur-jump! (siter-cursor it) dir (segment-length s))
    s))

;; The same, returning #f at a sentinel -- which is how a traversal ends.
(define (sek-iter-segment-and-jump*! it dir)
  (check-valid! it 'sek-iter-segment)
  (let ((c (siter-cursor it)))
    (and (not (cur-finished? c))
         (let ((s (cur-segment c dir)))
           (cur-jump! c dir (segment-length s))
           s))))

;; ------------------------------------------------------------------ writing

;; Writing through an iterator requires the chunk under the cursor to be
;; uniquely owned by the sequence.  When it is, the write is a vector
;; store.  When it is not, the sequence takes ownership of the path to it
;; -- copying the shared chunks -- and the cursor is rebuilt, so the first
;; write to a shared chunk is expensive and the rest are not.  The write
;; invalidates every other iterator on the sequence.
(define (ensure-owned! it)
  (let* ((e (siter-seq it))
         (c (siter-cursor it))
         (ch (cur-chunk c)))
    (if (and ch (chunk-owned? ch (esek-id e)))
        (set-siter-birth! it (esek-invalidate-iterators-except! e))
        (let ((i (cur-index c)))
          (esek-own-at! e i)
          (set-siter-birth! it (esek-iterator-born! e))
          (reload! it)
          (cur-reach! c i)))))

(define (check-writable it who)
  (check-valid! it who)
  (unless (eq? (siter-kind it) 'e)
    (sek-argument-error who "iterator is on a persistent sequence"))
  (when (cur-finished? (siter-cursor it))
    (sek-argument-error who "iterator is at a sentinel")))

(define (sek-iter-set! it x)
  (check-writable it 'sek-iter-set!)
  (ensure-owned! it)
  (let ((c (siter-cursor it)))
    (vector-set! (cur-support c) (cur-icur c) x)))

(define (sek-iter-writable-segment it dir)
  (check-writable it 'sek-iter-writable-segment)
  (ensure-owned! it)
  (cur-segment (siter-cursor it) dir))

;; --------------------------------------------------------------- validation

;; Check that the cursor's cached segment really describes the position
;; it claims, at every level of the path.
(define (sek-iter-check it)
  (check-valid! it 'sek-iter-check)
  (let loop ((c (siter-cursor it)))
    (let ((p (cur-path c)))
      (if (or (eq? p 'sf) (eq? p 'sb))
          (unless (and (= (cur-icur c) 0) (= (cur-ishd c) 0) (= (cur-istl c) 0)
                       (not (cur-chunk c)))
            (sek-check-failure "iterator: malformed sentinel position"))
          (begin
            (unless (and (<= (cur-ishd c) (cur-icur c)) (< (cur-icur c) (cur-istl c)))
              (sek-check-failure "iterator: current index outside its segment"))
            (unless (<= (cur-istl c) (vector-length (cur-support c)))
              (sek-check-failure "iterator: segment outside its support"))
            (let ((ch (cur-chunk c)))
              (when ch
                (unless (eq? (cur-support c) (chunk-data ch))
                  (sek-check-failure "iterator: segment is not part of its chunk"))
                (unless (< (icur-sch c) (chunk-length ch))
                  (sek-check-failure "iterator: index outside its chunk"))))
            (when (cur? p) (loop p))))))
  it)
