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
     ((vector? r)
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
