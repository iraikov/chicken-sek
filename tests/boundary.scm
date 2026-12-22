;;
;; Lengths at the edges of the representation: around the short-sequence
;; threshold, around one and two chunk capacities, every split point of
;; each, and pushes and pops that fill and empty the inner chunks.
;;

(define (edge-lengths k t)
  (delete-duplicates
   (filter (lambda (n) (>= n 0))
           (list 0 1 2 (- t 1) t (+ t 1) (- k 1) k (+ k 1)
                 (- (* 2 k) 1) (* 2 k) (+ (* 2 k) 1) (+ (* 4 k) 3)))))

(define (check-boundaries k t)
  (for-each
   (lambda (n)
     (let* ((xs (range n))
            (p (list->psek xs)))
       (do ((i 0 (+ i 1))) ((> i n))
         (receive (a b) (psek-split p i)
           (sek-validate-psek a)
           (sek-validate-psek b)
           (test (take xs i) (psek->list a))
           (test (drop xs i) (psek->list b))
           (test (append (drop xs i) (take xs i)) (psek->list (psek-append b a)))
           (test (take xs i) (psek->list (psek-take p i)))
           (test (drop xs i) (psek->list (psek-drop p i)))))
       ;; push and pop past a capacity at the front, which fills and empties
       ;; the inner chunks and wraps the leaf supports
       (let ((e (list->esek xs)))
         (do ((i 0 (+ i 1))) ((= i (+ k 3))) (esek-cons! e (- -1 i)))
         (do ((i 0 (+ i 1))) ((= i (+ k 3))) (esek-pop-front! e))
         (let ((snap (esek-snapshot e)))
           (for-each
            (lambda (v)
              (esek-add! v 'end)
              (esek-cons! v 'front)
              (test (append '(front) xs '(end)) (esek->list v))
              (sek-validate-esek v))
            (list (esek-copy e mode: 'share) (esek-copy e) (psek-edit snap)))
           (when (> n 0)
             (let ((it (sek-iterator e (quotient n 2)))
                   (other (sek-iterator e)))
               (sek-iter-set! it 'new)
               (test 'new (sek-iter-get it))
               (test-error (sek-iter-get other))))
           (test xs (psek->list p))
           (test xs (psek->list snap))))
       ;; a copy within one sequence reads its source as it was, in both
       ;; directions of overlap
       (for-each
        (lambda (start)
          (let* ((dst (list->esek xs))
                 (before (esek-snapshot dst))
                 (size (- n start)))
            (esek-copy! dst start dst 0 size)
            (test (append (take xs start) (take xs size)) (esek->list dst))
            (test xs (psek->list before))
            (let ((dst2 (list->esek xs)))
              (esek-copy! dst2 0 dst2 start n)
              (test (append (drop xs start) (drop xs size)) (esek->list dst2)))))
        (if (> n 3) '(0 1 2) '(0)))
       (let* ((fill (list->esek xs))
              (fill-before (esek-snapshot fill)))
         (esek-fill! fill 'filled)
         (test (make-list n 'filled) (esek->list fill))
         (test xs (psek->list fill-before)))))
   (edge-lengths k t)))

(test-group "lengths at the edges"
  (for-each
   (lambda (cfg)
     (configure! cfg)
     (test-group (cfg-name cfg)
       (check-boundaries (car cfg) (caddr cfg))))
   '((2 2 0) (3 2 1) (4 3 2) (8 4 6) (128 16 32)))
  (configure-default!)
  ;; a sequence made from a vector is a copy of it
  (let* ((raw (vector 1 2 3))
         (p (vector->psek raw)))
    (vector-set! raw 1 'changed)
    (test '(1 2 3) (psek->list p))))

;; Chunks are copied in C, by a plain memmove into a vector still in the
;; nursery and through the write barrier into one that is not; both paths
;; must keep their values when a minor collection moves the objects.
(test-group "the block copy keeps values across collections"
  (test-assert (sek-check-block-copy)))
