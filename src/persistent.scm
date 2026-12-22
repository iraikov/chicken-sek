;;
;; Persistent sequences -- Chargueraud & Pottier, ICFP 2026, section 3.5.
;;
;; A persistent sequence wraps its *representation*, which is one of
;;   * #f, the empty sequence;
;;   * a vector of 1..T elements, the compact representation of a short
;;     sequence (the paper's One and Short, unified);
;;   * a level of a Sek tree (section 3.1), for everything longer.
;; The compact representation exists so that a short sequence costs O(n)
;; words instead of the O(K) of a level's two chunks.  It appears only at
;; the top of the structure; middle sequences are always trees.
;;
;; The representation is a sum of three cases, and the code below
;; dispatches on it with `cond`, as the tree code does.  It is not a
;; `define-datatype`: every persistent operation reads it, and the
;; datatype egg's `cases` applies a procedure to a freshly built argument
;; list on each dispatch, which cost more than the operations themselves.
;;

(define-fast-record sek:psek (make-psek-record rep) psek? (rep psek-rep))

(define empty-psek (make-psek-record #f))

(define (wrap-rep r) (if r (make-psek-record r) empty-psek))
(define-inline (psek-short v) (make-psek-record v))
(define-inline (psek-tree t) (make-psek-record t))

(define-inline (check-psek who v)
  (unless (psek? v) (sek-type-error who "psek" v)))

(define (rep-length r)
  (cond
   ((not r) 0)
   ((vector? r) (vector-length r))
   (else (lvl-weight r))))

(define (psek-length s)
  (check-psek 'psek-length s)
  (rep-length (psek-rep s)))

(define (psek-empty? s)
  (check-psek 'psek-empty? s)
  (not (psek-rep s)))

;; ------------------------------------------------------ representation swaps

;; A tree that has become short enough is folded back into a vector, which
;; keeps the space bound of short sequences independent of K.
(define (normalize t)
  (cond
   ((not t) #f)
   ((fx<= (lvl-weight t) (short-threshold)) (tree->vector t))
   (else t)))

(define (psek-of-tree t) (wrap-rep (normalize t)))

(define (tree->vector t)
  (let ((v (make-vector (pt-weight t) #f))
        (i 0))
    (pt-for-each t 0 (lambda (x) (vector-set! v i x) (set! i (fx+ i 1))))
    v))

;; A compact vector holds at most T <= K elements, so it fits in one chunk.
(define (vector->tree v)
  (let ((k (capacity-at 0)))
    (make-level (chunk-of-vector v k unit-measure no-owner) #f (make-chunk k no-owner))))

(define (rep->tree r)
  (if (vector? r) (vector->tree r) r))

(define (rep->list r)
  (cond
   ((not r) '())
   ((vector? r) (vector->list r))
   (else
    (let ((acc '()))
      (pt-for-each r 0 (lambda (x) (set! acc (cons x acc))))
      (reverse! acc)))))

;; ------------------------------------------------------------------ building

;; The tree of n > 0 elements, element i being (proc i), every chunk owned
;; by owner, built a whole chunk at a time.  The first chunk is the front,
;; the last is the back, and everything between is pushed into the middle
;; sequence.  Every chunk but the last is full, so the density invariant
;; holds by construction.  proc is called on 0 through n-1 in order.
(define (build-tree n proc owner)
  (let* ((k (capacity-at 0))
         (chunk-at (lambda (i len)
                     (chunk-build k len (lambda (j) (proc (+ i j))) owner))))
    (if (<= n k)
        (make-level (chunk-at 0 n) #f (make-chunk k owner))
        (let* ((rest (remainder n k))
               (last-start (- n (if (= rest 0) k rest)))
               (front (chunk-at 0 k))
               (middle (let loop ((i k) (t #f))
                         (if (>= i last-start)
                             t
                             (loop (+ i k) (pt-push-back t (chunk-at i k) k 1 owner)))))
               (back (chunk-at last-start (- n last-start))))
          (make-level front middle back)))))

(define (psek-build n proc)
  (cond
   ((= n 0) empty-psek)
   ((<= n (short-threshold))
    (let ((v (make-vector n)))
      (do ((i 0 (+ i 1))) ((= i n) (psek-short v))
        (vector-set! v i (proc i)))))
   (else (psek-tree (build-tree n proc no-owner)))))

;; A builder for callers that do not know the length in advance: elements
;; are collected into a chunk-sized buffer, and a whole chunk is emitted
;; when it fills.  One chunk is held back so that the last full one can
;; become the back of the level when the buffer is empty at the end.
(define-fast-record sek:builder
  (make-bld buf n cap front held middle)
  bld?
  (buf bld-buf set-bld-buf!)
  (n bld-n set-bld-n!)
  (cap bld-cap)
  (front bld-front set-bld-front!)
  (held bld-held set-bld-held!)
  (middle bld-middle set-bld-middle!))

(define (make-psek-builder)
  (let ((k (capacity-at 0)))
    (make-bld (make-vector k #f) 0 k #f #f #f)))

(define (psek-builder-emit! b c)
  (cond
   ((not (bld-front b)) (set-bld-front! b c))
   ((not (bld-held b)) (set-bld-held! b c))
   (else
    (let ((h (bld-held b)))
      (set-bld-middle! b (pt-push-back (bld-middle b) h (chunk-weight h) 1 no-owner))
      (set-bld-held! b c)))))

;; The buffer is full: hand it over as a chunk and start a new one.
(define (psek-builder-cut! b)
  (psek-builder-emit! b (chunk-of-fresh-vector (bld-buf b) no-owner))
  (set-bld-buf! b (make-vector (bld-cap b) #f))
  (set-bld-n! b 0))

(define-inline (psek-builder-add! b x)
  (let ((n (bld-n b)))
    (vector-set! (bld-buf b) n x)
    (let ((n* (fx+ n 1)))
      (if (fx< n* (bld-cap b))
          (set-bld-n! b n*)
          (psek-builder-cut! b)))))

(define (psek-builder-close b)
  (let* ((k (bld-cap b))
         (n (bld-n b))
         (buf (bld-buf b))
         (partial (lambda ()
                    (and (> n 0) (chunk-build k n (lambda (i) (vector-ref buf i)) no-owner))))
         (front (bld-front b))
         (held (bld-held b)))
    (cond
     ;; nothing emitted: everything is still in the buffer, which may yet
     ;; be too long for the compact representation
     ((not front)
      (cond
       ((= n 0) empty-psek)
       ((<= n (short-threshold)) (psek-short (vector-copy buf 0 n)))
       (else (psek-tree (make-level (partial) #f (make-chunk k no-owner))))))
     (else
      (receive (mid back)
          (cond
           ((partial)
            => (lambda (last)
                 (values (if held
                             (pt-push-back (bld-middle b) held (chunk-weight held) 1 no-owner)
                             (bld-middle b))
                         last)))
           (held (values (bld-middle b) held))
           (else (values (bld-middle b) (make-chunk k no-owner))))
        (psek-of-tree (make-level front mid back)))))))

;; ------------------------------------------------------------------ push/pop

(define (psek-cons s x)
  (check-psek 'psek-cons s)
  (let ((r (psek-rep s))
        (T (short-threshold)))
    (wrap-rep
     (cond
      ((not r) (if (>= T 1) (vector x) (pt-push-front #f x 1 0 no-owner)))
      ((vector? r)
       (if (< (vector-length r) T)
           (let ((v (make-vector (+ (vector-length r) 1) x)))
             (vector-copy! v 1 r)
             v)
           (pt-push-front (vector->tree r) x 1 0 no-owner)))
      (else (pt-push-front r x 1 0 no-owner))))))

(define (psek-add s x)
  (check-psek 'psek-add s)
  (let ((r (psek-rep s))
        (T (short-threshold)))
    (wrap-rep
     (cond
      ((not r) (if (>= T 1) (vector x) (pt-push-back #f x 1 0 no-owner)))
      ((vector? r)
       (if (< (vector-length r) T)
           (let ((v (make-vector (+ (vector-length r) 1) x)))
             (vector-copy! v 0 r)
             v)
           (pt-push-back (vector->tree r) x 1 0 no-owner)))
      (else (pt-push-back r x 1 0 no-owner))))))

(define psek-push-front psek-cons)
(define psek-push-back psek-add)

;; Both return two values: the element removed and the rest.
(define (psek-pop-front s)
  (check-psek 'psek-pop-front s)
  (let ((r (psek-rep s)))
    (cond
     ((not r) (sek-argument-error 'psek-pop-front "sequence is empty"))
     ((vector? r)
      (values (vector-ref r 0)
              (wrap-rep (if (= (vector-length r) 1) #f (vector-copy r 1)))))
     (else
      (receive (x t) (pt-pop-front r 0 no-owner)
        (values x (psek-of-tree t)))))))

(define (psek-pop-back s)
  (check-psek 'psek-pop-back s)
  (let ((r (psek-rep s)))
    (cond
     ((not r) (sek-argument-error 'psek-pop-back "sequence is empty"))
     ((vector? r)
      (let ((n (vector-length r)))
        (values (vector-ref r (- n 1))
                (wrap-rep (if (= n 1) #f (vector-copy r 0 (- n 1)))))))
     (else
      (receive (x t) (pt-pop-back r 0 no-owner)
        (values x (psek-of-tree t)))))))

(define (psek-first s)
  (check-psek 'psek-first s)
  (let ((r (psek-rep s)))
    (cond
     ((not r) (sek-argument-error 'psek-first "sequence is empty"))
     ((vector? r) (vector-ref r 0))
     (else (pt-ref r 0 0)))))

(define (psek-last s)
  (check-psek 'psek-last s)
  (let ((r (psek-rep s)))
    (cond
     ((not r) (sek-argument-error 'psek-last "sequence is empty"))
     ((vector? r) (vector-ref r (- (vector-length r) 1)))
     (else (pt-ref r (fx- (lvl-weight r) 1) 0)))))

;; ------------------------------------------------------------------ get/set

;; An index must be a fixnum: a length is a fixnum, so a bignum index is
;; out of range by definition, and the code below indexes with fixnum
;; operations.
(define (check-index who n i)
  (unless (and (fixnum? i) (fx>= i 0) (fx< i n))
    (if (exact-integer? i)
        (sek-bounds-error who "index out of range" i n)
        (sek-type-error who "exact integer" i))))

(define (check-split-index who n i)
  (unless (and (fixnum? i) (fx>= i 0) (fx<= i n))
    (if (exact-integer? i)
        (sek-bounds-error who "index out of range" i n)
        (sek-type-error who "exact integer" i))))

(define (psek-ref/who who s i)
  (check-psek who s)
  (let ((r (psek-rep s)))
    (check-index who (rep-length r) i)
    (if (vector? r) (vector-ref r i) (pt-ref r i 0))))

(define (psek-ref s i) (psek-ref/who 'psek-ref s i))

(define (psek-set s i x)
  (check-psek 'psek-set s)
  (let ((r (psek-rep s)))
    (check-index 'psek-set (rep-length r) i)
    (if (vector? r)
        (let ((v (vector-copy r)))
          (vector-set! v i x)
          (psek-short v))
        (let ((t (pt-set r i x 0 no-owner)))
          (if (eq? t r) s (psek-tree t))))))

;; --------------------------------------------------------- concat and split

;; The concatenation without the argument checks, for callers that have
;; made them and want an error to name the operation they export.
(define (append-psek who s1 s2)
  (let ((r1 (psek-rep s1))
        (r2 (psek-rep s2)))
    (check-append-length who (rep-length r1) (rep-length r2))
    (cond
     ((not r1) s2)
     ((not r2) s1)
     ((and (vector? r1) (vector? r2)
           (<= (+ (vector-length r1) (vector-length r2)) (short-threshold)))
      (psek-short (vector-append r1 r2)))
     (else (psek-of-tree (pt-concat (rep->tree r1) (rep->tree r2) 0 no-owner))))))

(define (psek-append s1 s2)
  (check-psek 'psek-append s1)
  (check-psek 'psek-append s2)
  (append-psek 'psek-append s1 s2))

;; Split into the first i elements and the rest.
(define (psek-split s i)
  (check-psek 'psek-split s)
  (let* ((r (psek-rep s))
         (n (rep-length r)))
    (check-split-index 'psek-split n i)
    (cond
     ((= i 0) (values empty-psek s))
     ((= i n) (values s empty-psek))
     ((vector? r) (values (psek-short (vector-copy r 0 i)) (psek-short (vector-copy r i))))
     (else
      (receive (t1 t2) (pt-split r i no-owner)
        (values (psek-of-tree t1) (psek-of-tree t2)))))))

;; One-sided splits, which build only the half that is wanted.
(define (psek-take s i)
  (check-psek 'psek-take s)
  (let* ((r (psek-rep s))
         (n (rep-length r)))
    (check-split-index 'psek-take n i)
    (cond
     ((= i 0) empty-psek)
     ((= i n) s)
     ((vector? r) (psek-short (vector-copy r 0 i)))
     (else (psek-of-tree (pt-take r i no-owner))))))

(define (psek-drop s i)
  (check-psek 'psek-drop s)
  (let* ((r (psek-rep s))
         (n (rep-length r)))
    (check-split-index 'psek-drop n i)
    (cond
     ((= i 0) s)
     ((= i n) empty-psek)
     ((vector? r) (psek-short (vector-copy r i)))
     (else (psek-of-tree (pt-drop r i no-owner))))))

;; -------------------------------------------------------------- conversions

(define (psek->list s)
  (check-psek 'psek->list s)
  (rep->list (psek-rep s)))

(define (psek->vector s)
  (check-psek 'psek->vector s)
  (let ((r (psek-rep s)))
    (cond
     ((not r) (vector))
     ((vector? r) (vector-copy r))
     (else (tree->vector r)))))

(define (psek-for-each s proc)
  (check-psek 'psek-for-each s)
  (check-procedure 'psek-for-each proc)
  (let ((r (psek-rep s)))
    (cond
     ((not r) (void))
     ((vector? r) (vector-for-each proc r))
     (else (pt-for-each r 0 proc)))))

(define (psek-map s proc)
  (check-psek 'psek-map s)
  (check-procedure 'psek-map proc)
  (let ((r (psek-rep s)))
    (cond
     ((not r) empty-psek)
     ((vector? r) (psek-short (vector-map proc r)))
     (else
      (let ((b (make-psek-builder)))
        (pt-for-each r 0 (lambda (x) (psek-builder-add! b (proc x))))
        (psek-builder-close b))))))

(define (list->psek xs)
  (unless (list? xs) (sek-type-error 'list->psek "list" xs))
  (let ((n (length xs)))
    (cond
     ((= n 0) empty-psek)
     ((<= n (short-threshold)) (psek-short (list->vector xs)))
     (else
      (let ((b (make-psek-builder)))
        (for-each (lambda (x) (psek-builder-add! b x)) xs)
        (psek-builder-close b))))))

(define (vector->psek v)
  (unless (vector? v) (sek-type-error 'vector->psek "vector" v))
  (psek-build (vector-length v) (lambda (i) (vector-ref v i))))

(define (psek . xs) (list->psek xs))
