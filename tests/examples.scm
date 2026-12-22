;;
;; The examples of the README, and a few larger scenarios at the default
;; capacities.
;;

(test-group "examples"
  ;; the overview example
  (let* ((p (list->psek '(1 2 3 4 5))))
    (test '(0 1 2 3 4 5) (psek->list (psek-push-front p 0)))
    (test '(1 2 3 4 5) (psek->list p))
    (let ((e (psek-edit p)))
      (esek-push-back! e 6)
      (esek-set! e 0 'a)
      (let ((q (esek-snapshot e)))
        (test '(a 2 3 4 5 6) (psek->list q))
        (test '(1 2 3 4 5) (psek->list p)))))

  (test '(2 3 4) (psek->list (psek-map (psek 1 2 3) add1)))
  (test-assert (not (sek-equal? (psek 1 2 3) (psek 1 2))))
  (test-error (psek-pop-front empty-psek))
  (test-error (psek-ref (psek 1 2) 2))
  (test-error (esek-pop-back! (make-esek)))
  (test-error (esek-ref (esek 1) 5))

  ;; a larger sequence at the default capacities
  (let* ((N 100000)
         (big (list->psek (range N))))
    (test-assert (sek-validate-psek big))
    (test N (psek-length big))
    (test 0 (psek-ref big 0))
    (test (- N 1) (psek-ref big (- N 1)))
    (test 54321 (psek-ref big 54321))
    (test 0 (psek-first big))
    (test (- N 1) (psek-last big))
    ;; repeated splitting and reassembly reproduce the original
    (let* ((pieces (let loop ((s big) (cuts '(7 1000 13 50000 3)) (acc '()))
                     (if (null? cuts)
                         (reverse (cons s acc))
                         (receive (a b) (psek-split s (car cuts))
                           (sek-validate-psek a)
                           (sek-validate-psek b)
                           (loop b (cdr cuts) (cons a acc))))))
           (rejoined (fold (lambda (piece s) (psek-append s piece)) empty-psek pieces)))
      (test N (apply + (map psek-length pieces)))
      (test-assert (sek-validate-psek rejoined))
      (test (range N) (psek->list rejoined))
      ;; indexing still works when chunks are no longer packed
      (test '(0 1 6 7 8 1006 60000 99999)
            (map (lambda (i) (psek-ref rejoined i)) '(0 1 6 7 8 1006 60000 99999)))
      ;; a generator streams, so a prefix does not walk the whole sequence
      (let ((g (sek->generator rejoined)))
        (test '(0 1 2) (list (g) (g) (g))))))

  ;; the iterator constructor takes a start index, -1 to the length
  (for-each
   (lambda (s)
     (test '((-1 #f) (0 a) (1 b) (2 c) (3 #f))
           (map (lambda (i)
                  (let ((it (sek-iterator s i)))
                    (list (sek-iter-index it)
                          (and (not (sek-iter-finished? it)) (sek-iter-get it)))))
                '(-1 0 1 2 3)))
     (test-error (sek-iterator s 4))
     (test-error (sek-iterator s -2)))
   (list (list->psek '(a b c)) (list->esek '(a b c))))
  (test-assert (sek-iter-finished? (sek-iterator empty-psek)))
  (let ((it (sek-iterator (list->esek '(1 2 3)) 2)))
    (sek-iter-move! it 'backward)
    (test 2 (sek-iter-get it)))

  ;; a queue built ephemerally, snapshotted midway
  (let ((qe (make-esek)))
    (do ((i 0 (+ i 1))) ((= i 20000)) (esek-push-back! qe i))
    (let ((half (esek-snapshot qe)))
      (do ((i 0 (+ i 1))) ((= i 10000)) (esek-pop-front! qe))
      (do ((i 0 (+ i 1))) ((= i 5000)) (esek-push-front! qe (- (+ i 1))))
      (test-assert (sek-validate-esek qe))
      (test-assert (sek-validate-psek half))
      (test (range 20000) (psek->list half))
      (test 15000 (esek-length qe))
      (test (append (reverse (map (lambda (i) (- (+ i 1))) (range 5000)))
                    (map (lambda (i) (+ i 10000)) (range 10000)))
            (esek->list qe)))))
