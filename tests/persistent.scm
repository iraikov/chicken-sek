;;
;; Differential random testing of persistent sequences against lists: a
;; pool of versions, sharing common ancestors, is operated upon, and the
;; invariants are validated after every step.
;;

(define (check-model s xs where)
  (sek-validate-psek s)
  (unless (equal? (psek->list s) xs)
    (error 'persistent-tests where (psek->list s) xs))
  (unless (equal? (stream->list s) xs)
    (error 'persistent-tests (string-append where ": streamed") (stream->list s) xs))
  (unless (= (psek-length s) (length xs))
    (error 'persistent-tests (string-append where ": length") (psek-length s) (length xs))))

(define persistent-counter 0)
(define (persistent-next!)
  (set! persistent-counter (+ persistent-counter 1))
  persistent-counter)

(define persistent-max-length 400)

;; pool: a vector of (seq . list) pairs
(define (persistent-step! pool)
  (let* ((n (vector-length pool))
         (i (random-int n))
         (m (vector-ref pool i))
         (s (car m))
         (xs (cdr m))
         (len (length xs))
         (op (random-int 14))
         (m* (case op
               ((0 1) (let ((x (persistent-next!)))
                        (cons (psek-push-front s x) (cons x xs))))
               ((2 3 4) (let ((x (persistent-next!)))
                          (cons (psek-push-back s x) (append xs (list x)))))
               ((5) (if (zero? len)
                        m
                        (receive (x s*) (psek-pop-front s)
                          (unless (equal? x (car xs)) (error 'pop-front x (car xs)))
                          (cons s* (cdr xs)))))
               ((6) (if (zero? len)
                        m
                        (receive (x s*) (psek-pop-back s)
                          (unless (equal? x (last xs)) (error 'pop-back x (last xs)))
                          (cons s* (take xs (- len 1))))))
               ((7) (if (zero? len)
                        m
                        (let ((j (random-int len))
                              (x (persistent-next!)))
                          (unless (equal? (psek-ref s j) (list-ref xs j))
                            (error 'ref j (psek-ref s j) (list-ref xs j)))
                          (cons (psek-set s j x) (append (take xs j) (list x) (drop xs (+ j 1)))))))
               ((8 9) (let ((m2 (vector-ref pool (random-int n))))
                        (if (> (+ len (length (cdr m2))) persistent-max-length)
                            m
                            (cons (psek-append s (car m2)) (append xs (cdr m2))))))
               ((10 11) (let ((j (random-int (+ len 1))))
                          (receive (s1 s2) (psek-split s j)
                            (check-model s1 (take xs j) "split left")
                            (check-model s2 (drop xs j) "split right")
                            (if (zero? (random-int 2))
                                (cons s1 (take xs j))
                                (cons s2 (drop xs j))))))
               ((12) (let ((j (random-int (+ len 1))))
                       (cons (psek-take s j) (take xs j))))
               ((13) (let ((j (random-int (+ len 1))))
                       (cons (psek-drop s j) (drop xs j))))
               (else m))))
    (check-model (car m*) (cdr m*) (string-append "op " (number->string op)))
    ;; sometimes overwrite a different slot, so that old versions survive
    (vector-set! pool (if (zero? (random-int 4)) (random-int n) i) m*)))

(define (run-persistent-random-tests steps slots)
  (let ((pool (make-vector slots (cons empty-psek '()))))
    (do ((k 0 (+ k 1))) ((= k steps) #t)
      (persistent-step! pool))))

(test-group "persistent sequences, randomized"
  (for-each
   (lambda (cfg)
     (configure! cfg)
     (test-assert (cfg-name cfg)
       (every (lambda (seed)
                (random-seed! seed)
                (run-persistent-random-tests 1500 6))
              '(1 2 3))))
   configurations)
  (configure-default!))

(test-group "persistent sequences, by hand"
  (let ((s (list->psek (range 1000))))
    (test 1000 (psek-length s))
    (test (range 1000) (psek->list s))
    (test 777 (psek-ref s 777))
    (receive (a b) (psek-split s 500)
      (test (range 500) (psek->list a))
      (test (range 1000) (psek->list (psek-append a b)))))
  (test '(1 2 3) (psek->list (psek 1 2 3)))
  (test '(a b) (stream->list (psek 'a 'b)))
  (test-assert (sek-equal? (psek 1 2 3) (list->psek '(1 2 3)))))
