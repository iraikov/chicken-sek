;;
;; Randomized testing of the iterators against a model that is just a list
;; and an integer position in [-1, n].
;;

(define (iter-walk it dir)
  (let loop ((acc '()))
    (if (sek-iter-finished? it)
        (reverse acc)
        (let ((x (sek-iter-get it)))
          (sek-iter-move! it dir)
          (loop (cons x acc))))))

(define (iter-fail . args) (apply error 'iterator-tests args))

(define (check-traversals s xs)
  (let ((n (length xs)))
    (unless (equal? (iter-walk (sek-iterator s 0) 'forward) xs)
      (iter-fail "forward walk" xs))
    (unless (equal? (iter-walk (sek-iterator s (- n 1)) 'backward) (reverse xs))
      (iter-fail "backward walk" xs))
    ;; from a sentinel, the first move enters the sequence
    (let ((it (sek-iterator s -1)))
      (sek-iter-move! it 'forward)
      (unless (equal? (iter-walk it 'forward) xs) (iter-fail "walk from the front sentinel" xs)))
    (let ((it (sek-iterator s n)))
      (sek-iter-move! it 'backward)
      (unless (equal? (iter-walk it 'backward) (reverse xs))
        (iter-fail "walk from the back sentinel" xs)))))

(define (random-cursor-walk s xs)
  (let* ((n (length xs))
         (it (sek-iterator s -1)))
    (let loop ((pos -1) (steps 0))
      (when (< steps 200)
        (let* ((op (random-int 6))
               (pos* (case op
                       ((0 1 2) (if (= pos n) pos (begin (sek-iter-move! it 'forward) (+ pos 1))))
                       ((3 4) (if (= pos -1) pos (begin (sek-iter-move! it 'backward) (- pos 1))))
                       (else (let ((target (- (random-int (+ n 2)) 1)))
                               (sek-iter-reach! it target)
                               target))))
               (done? (or (= pos* -1) (= pos* n))))
          (sek-iter-check it)
          (unless (= (sek-iter-index it) pos*)
            (iter-fail "index" op (sek-iter-index it) pos*))
          (unless (eq? (sek-iter-finished? it) done?)
            (iter-fail "finished?" op pos*))
          (unless (or done? (equal? (sek-iter-get it) (list-ref xs pos*)))
            (iter-fail "get" op pos* (sek-iter-get it) (list-ref xs pos*)))
          (loop pos* (+ steps 1)))))
    #t))

(define (run-iterator-random-tests)
  (every
   (lambda (n)
     (let* ((xs (map (lambda (i) (list 'x i)) (range n)))
            (p (list->psek xs))
            (e (list->esek xs)))
       (check-traversals p xs)
       (check-traversals e xs)
       (random-cursor-walk p xs)
       (random-cursor-walk e xs)
       ;; a sequence that has been split and rejoined has partially filled
       ;; chunks, which exercises the two-segments-per-chunk case
       (when (> n 3)
         (receive (a b) (psek-split p (quotient n 3))
           (let ((q (psek-append b a))
                 (ys (append (drop xs (quotient n 3)) (take xs (quotient n 3)))))
             (check-traversals q ys)
             (random-cursor-walk q ys)
             (check-traversals (psek-edit q) ys)
             (random-cursor-walk (psek-edit q) ys))))
       #t))
   '(0 1 2 5 17 60 300)))

;; An ephemeral sequence whose inner chunks are both full.
(define (inner-full)
  (let ((e (make-esek)))
    (do ((i 0 (+ i 1))) ((= i 300)) (esek-push-front! e (- -1 i)))
    (do ((i 0 (+ i 1))) ((= i 300)) (esek-push-back! e i))
    e))

(test-group "iterators, randomized"
  (for-each
   (lambda (cfg)
     (configure! cfg)
     (test-assert (cfg-name cfg)
       (every (lambda (seed) (random-seed! seed) (run-iterator-random-tests)) '(1 2 3))))
   '((2 2 0) (3 2 2) (4 4 4) (8 4 6) (128 16 32)))
  (configure-default!))

(test-group "iterators, by hand"
  ;; writing through an iterator
  (let* ((e (list->esek (range 500)))
         (it (sek-iterator e)))
    (do ((i 0 (+ i 1))) ((= i 500))
      (sek-iter-set! it (- i))
      (sek-iter-move! it))
    (test (map - (range 500)) (esek->list e))
    (test-assert (sek-validate-esek e)))

  ;; ... and the write must not disturb a snapshot taken beforehand
  (let* ((e2 (list->esek (range 300)))
         (snap (esek-snapshot e2))
         (it2 (sek-iterator e2)))
    (do ((i 0 (+ i 1))) ((= i 300))
      (sek-iter-set! it2 'z)
      (sek-iter-move! it2))
    (test (range 300) (psek->list snap))
    (test (make-list 300 'z) (esek->list e2)))

  ;; invalidation
  (let* ((e4 (list->esek '(1 2 3)))
         (it4 (sek-iterator e4)))
    (test 1 (sek-iter-get it4))
    (esek-push-back! e4 4)
    (test-error (sek-iter-get it4))
    (test-error (sek-iter-move! it4))
    (test-assert (sek-usage-error?
                  (handle-exceptions exn exn (sek-iter-index it4)))))

  ;; a write through one iterator invalidates the others
  (let* ((e (list->esek '(1 2 3)))
         (a (sek-iterator e))
         (b (sek-iterator e)))
    (sek-iter-set! a 'x)
    (test 'x (sek-iter-get a))
    (test-error (sek-iter-get b)))

  ;; a persistent iterator is never invalidated, and cannot write
  (let* ((p5 (list->psek '(1 2 3)))
         (it5 (sek-iterator p5)))
    (test 1 (sek-iter-get it5))
    (test-error (sek-iter-set! it5 'no)))

  ;; moving past a sentinel is an error, and so is reading at one
  (let ((it7 (sek-iterator (list->psek '(1 2)) -1)))
    (test-assert (sek-iter-finished? it7))
    (test -1 (sek-iter-index it7))
    (test-error (sek-iter-move! it7 'backward))
    (test-error (sek-iter-get it7)))
  (let ((it (sek-iterator (psek) 0)))
    (test-assert (sek-iter-finished? it))
    (test 0 (sek-iter-index it)))

  ;; an iterator walks an ephemeral sequence's inner chunks where they are
  (let* ((e (inner-full))
         (l (esek->list e))
         (it (sek-iterator e)))
    (test l (iter-walk (sek-iterator e 0) 'forward))
    (test (reverse l) (iter-walk (sek-iterator e (- (length l) 1)) 'backward))
    (test-assert
     (every (lambda (i) (sek-iter-reach! it i) (equal? (sek-iter-get it) (list-ref l i)))
            (range (length l))))
    ;; snapshots are reads: the iterator survives them
    (let* ((s (esek-snapshot e))
           (s2 (esek-snapshot e)))
      (test l (psek->list s))
      (test l (psek->list s2))
      (test (list-ref l 7) (begin (sek-iter-reach! it 7) (sek-iter-get it)))
      ;; the next update adopts the fold the snapshots left
      (esek-push-back! e 'end)
      (test-error (sek-iter-get it))
      (test-assert (sek-validate-esek e))
      (test (append l '(end)) (esek->list e))
      (test l (psek->list s))
      (test l (psek->list s2))
      (test (append l '(end)) (psek->list (esek-snapshot e)))
      (esek-pop-back! e)
      (test l (esek->list e))))

  ;; writing through an iterator into each inner chunk
  (let* ((e2 (inner-full))
         (l (esek->list e2))
         (snap (esek-snapshot e2))
         (n (esek-length e2))
         (it2 (sek-iterator e2))
         (targets (list 130 (- n 131))))
    (for-each (lambda (i) (sek-iter-reach! it2 i) (sek-iter-set! it2 'x)) targets)
    (test (map (lambda (x i) (if (memv i targets) 'x x)) l (range n)) (esek->list e2))
    (test l (psek->list snap))
    (test-assert (sek-validate-esek e2))))
