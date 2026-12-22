;;
;; A runtime validation function -- Chargueraud & Pottier, ICFP 2026,
;; Appendix A, Figure 19.  These checks document the invariants of the
;; data structure, and the randomized tests run them after every step so
;; that a bug is caught at the step that introduces it.
;;

(define-syntax want
  (syntax-rules ()
    ((_ e msg arg ...) (unless e (sek-check-failure msg arg ...)))))

;; c holds items of depth d; owner is the id of the ephemeral sequence
;; that owns this structure, or #f for a persistent one.
(define (check-chunk c d owner)
  (want (chunk-well-formed? c) "malformed chunk view or support" d)
  (want (= (chunk-capacity c) (capacity-at d))
        "chunk has the wrong capacity" d (chunk-capacity c) (capacity-at d))
  (when (chunk-owned? c owner)
    (want (chunk-aligned? c) "owned chunk is not aligned with its support" d))
  (let* ((mw (measure-at d))
         (w (let loop ((i 0) (w 0))
              (if (= i (chunk-length c))
                  w
                  (loop (+ i 1) (+ w (mw (chunk-ref c i))))))))
    (want (= w (chunk-weight c))
          "chunk records the wrong weight" d (chunk-weight c) w)))

;; t is a tree at depth d.
(define (check-tree t d owner)
  (when t
    (let ((f (lvl-front t))
          (m (lvl-middle t))
          (b (lvl-back t)))
      (want (> (lvl-weight t) 0) "level has weight 0" d)
      ;; invariant 1
      (when (or (chunk-empty? f) (chunk-empty? b))
        (want (not m) "invariant 1: an empty side beside a nonempty middle" d))
      (check-chunk f d owner)
      (check-chunk b d owner)
      (let ((wm (check-middle m d owner)))
        (want (= (lvl-weight t) (+ (chunk-weight f) wm (chunk-weight b)))
              "level records the wrong weight" d (lvl-weight t)
              (+ (chunk-weight f) wm (chunk-weight b)))))))

;; Check the middle sequence of a level of depth d and return its weight.
;; Its items are chunks of depth d items: invariants 2 and 3 live here.
(define (check-middle m d owner)
  (check-tree m (+ d 1) owner)
  (let ((k (capacity-at d))
        (total 0)
        (previous (capacity-at d)))
    (pt-items-for-each
     m (+ d 1)
     (lambda (c)
       (check-chunk c d owner)
       (want (> (chunk-length c) 0) "invariant 2: an empty chunk in a middle sequence" d)
       (want (> (+ previous (chunk-length c)) k)
             "invariant 3: adjacent chunks too sparse" d previous (chunk-length c))
       (set! previous (chunk-length c))
       (set! total (+ total (chunk-weight c)))))
    total))

(define (sek-validate-psek s)
  (unless (psek? s) (sek-type-error 'sek-validate-psek "psek" s))
  (let ((r (psek-rep s)))
    (cond
     ((not r) (void))
     ((rep-short? r)
      (want (<= 1 (vector-length r) (max 1 (short-threshold)))
            "compact sequence exceeds the threshold" (vector-length r) (short-threshold)))
     (else
      (check-tree r 0 no-owner)
      (want (> (lvl-weight r) (short-threshold))
            "sequence should use the compact representation" (lvl-weight r)))))
  s)

;; The corresponding validator for an ephemeral sequence (section 3.6).
;; Each inner chunk must be either empty or full, and a chunk carrying
;; this sequence's id must be aligned with its support.
(define (sek-validate-esek e)
  (unless (esek? e) (sek-type-error 'sek-validate-esek "esek" e))
  (let ((id (esek-id e))
        (f (esek-front e))
        (b (esek-back e)))
    (unless (eq? f empty-chunk) (check-chunk f 0 id))
    (unless (eq? b empty-chunk) (check-chunk b 0 id))
    (for-each
     (lambda (c name)
       (unless (eq? c empty-chunk)
         (check-chunk c 0 id)
         (want (chunk-full? c) "inner chunk is neither empty nor full"
               name (chunk-length c) (chunk-capacity c))))
     (list (esek-ifront e) (esek-iback e))
     '(ifront iback))
    (check-middle (esek-middle e) 0 id)
    (when (esek-folded e)
      (check-middle (esek-folded e) 0 no-owner)))
  e)

;; Whether x is in the nursery, where CHICKEN allocates new objects.
(define (in-nursery? x)
  ((foreign-lambda* bool ((scheme-object x)) "C_return(C_in_stackp(x));") x))

;; Allocate short-lived vectors until x has left the nursery, which it
;; does at the first minor collection while it is live.  The bound on the
;; allocation is generous, since a program can make the nursery as large
;; as it likes.
(define (until-moved x)
  (let ((junk (make-vector 8 #f)))
    (let loop ((i 0))
      (cond
       ((not (in-nursery? x)) #t)
       ((fx= i 100000000) (sek-check-failure "no collection moved a fresh object"))
       (else
        (vector-set! junk (fxand i 7) (make-vector 8 i))
        (loop (fx+ i 1)))))))

;; The block copy of src/chunk.scm takes two paths: a plain memmove into a
;; destination that is still in the nursery, and a store of each slot
;; through the write barrier into one that is not.  A store that skipped
;; the barrier would leave the destination pointing at the old addresses
;; of nursery objects once a minor collection had moved them.  This check
;; copies freshly made objects into a vector that has left the nursery
;; and into one that has not, in both directions of overlap, allocates
;; until a collection has moved the copied objects, and compares.  It
;; returns #t, or raises a sek condition naming the copy that lost its
;; values.
(define (sek-check-block-copy)
  (let* ((n 64)
         (expect (lambda (i) (list i (fx* i i))))
         ;; n fresh objects, all still in the nursery; a collection in
         ;; the middle of making them would leave some outside, so try
         ;; again
         (fresh (lambda ()
                  (let retry ((k 0))
                    (let ((v (make-vector n #f)))
                      (do ((i 0 (fx+ i 1))) ((fx= i n))
                        (vector-set! v i (expect i)))
                      (cond
                       ((and (in-nursery? v) (in-nursery? (vector-ref v 0))) v)
                       ((fx< k 10) (retry (fx+ k 1)))
                       (else (sek-check-failure "could not make objects in the nursery")))))))
         (holds? (lambda (v f)
                   (let loop ((i 0))
                     (or (fx= i n)
                         (and (equal? (vector-ref v i) (expect (f i)))
                              (loop (fx+ i 1)))))))
         (old (make-vector n #f)))
    ;; old is live across the next collection, which moves it out of the
    ;; nursery for good
    (until-moved old)
    (let ((src (fresh)))
      (blit! old 0 src 0 n)
      (until-moved (vector-ref src 0))
      (want (holds? old values) "block copy into the heap lost values"))
    (let ((src (fresh)))
      (blit! old 0 src 0 n)
      (blit! old 1 old 0 (fx- n 1))
      (until-moved (vector-ref src 0))
      (want (holds? old (lambda (i) (fxmax 0 (fx- i 1))))
            "overlapping block copy upward in the heap lost values"))
    (let ((src (fresh)))
      (blit! old 0 src 0 n)
      (blit! old 0 old 1 (fx- n 1))
      (until-moved (vector-ref src 0))
      (want (holds? old (lambda (i) (fxmin (fx- n 1) (fx+ i 1))))
            "overlapping block copy downward in the heap lost values"))
    (let ((young (fresh))
          (src (fresh)))
      (blit! young 0 src 0 n)
      (blit! young 1 young 0 (fx- n 1))
      (until-moved young)
      (want (holds? young (lambda (i) (fxmax 0 (fx- i 1))))
            "block copy into the nursery lost values"))
    #t))
