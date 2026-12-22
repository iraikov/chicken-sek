;;
;; Benchmarks for the sek egg: the core scenarios of racket-sek's suite
;; (section 4.3 of the paper), against lists and vectors where they apply.
;;
;; Compile for meaningful numbers:
;;   csc -O3 tests/bench.scm -o /tmp/sek-bench && /tmp/sek-bench [n]
;;
;; Each scenario reports nanoseconds per operation, averaged over enough
;; repetitions to run for at least a fifth of a second.
;;

(import scheme (chicken base) (chicken time) (chicken format)
        (chicken process-context) (chicken fixnum)
        sek)

(define n
  (let ((args (command-line-arguments)))
    (if (pair? args) (string->number (car args)) 1000000)))

;; A fixed sequence of pseudo-random indices, so that every contender
;; reads the same ones.  The generator is a 48-bit linear congruential
;; one whose top 31 bits are used, so the indices spread over the whole
;; sequence for any length below 2^31.
(define (make-indices count bound)
  (let ((v (make-vector count))
        (s 12345))
    (do ((i 0 (+ i 1))) ((= i count) v)
      (set! s (modulo (+ (* s 25214903917) 11) 281474976710656))
      (vector-set! v i (modulo (quotient s 131072) bound)))))

(define indices (make-indices 100000 n))

;; Run thunk, which performs ops operations, until at least 200 ms have
;; passed; report nanoseconds per operation.
(define (measure name ops thunk)
  (let loop ((reps 1))
    (let ((t0 (current-process-milliseconds)))
      (do ((i 0 (+ i 1))) ((= i reps)) (thunk))
      (let ((dt (- (current-process-milliseconds) t0)))
        (if (< dt 200)
            (loop (* reps 2))
            (printf "~a~a ~a ns/op~%"
                    name
                    (make-string (max 1 (- 44 (string-length name))) #\space)
                    (/ (round (* 10 (/ (* dt 1e6) (* reps ops)))) 10)))))))

(printf "sek benchmarks, n = ~a~%~%" n)

;; ------------------------------------------------------------ push and pop

(measure "esek push and pop at the back" (* 2 n)
  (lambda ()
    (let ((e (make-esek)))
      (do ((i 0 (fx+ i 1))) ((fx= i n)) (esek-push-back! e i))
      (do ((i 0 (fx+ i 1))) ((fx= i n)) (esek-pop-back! e)))))

(measure "psek push and pop at the back" (* 2 n)
  (lambda ()
    (let loop ((i 0) (p empty-psek))
      (if (fx< i n)
          (loop (fx+ i 1) (psek-push-back p i))
          (let pop ((p p))
            (unless (psek-empty? p)
              (receive (x p*) (psek-pop-back p) (pop p*))))))))

(measure "esek push and pop at the front" (* 2 n)
  (lambda ()
    (let ((e (make-esek)))
      (do ((i 0 (fx+ i 1))) ((fx= i n)) (esek-push-front! e i))
      (do ((i 0 (fx+ i 1))) ((fx= i n)) (esek-pop-front! e)))))

(measure "psek push and pop at the front" (* 2 n)
  (lambda ()
    (let loop ((i 0) (p empty-psek))
      (if (fx< i n)
          (loop (fx+ i 1) (psek-push-front p i))
          (let pop ((p p))
            (unless (psek-empty? p)
              (receive (x p*) (psek-pop-front p) (pop p*))))))))

(measure "list push and pop at the front" (* 2 n)
  (lambda ()
    (let loop ((i 0) (l '()))
      (if (fx< i n)
          (loop (fx+ i 1) (cons i l))
          (let pop ((l l)) (unless (null? l) (pop (cdr l))))))))

(measure "esek queue: push back, pop front" (* 2 n)
  (lambda ()
    (let ((e (make-esek)))
      (do ((i 0 (fx+ i 1))) ((fx= i n)) (esek-push-back! e i))
      (do ((i 0 (fx+ i 1))) ((fx= i n)) (esek-pop-front! e)))))

;; --------------------------------------------------------------- traversal

(define p (build-psek n (lambda (i) i)))
(define e (build-esek n (lambda (i) i)))
(define v (make-vector n 0))
(do ((i 0 (+ i 1))) ((= i n)) (vector-set! v i i))
(define l (psek->list p))

(measure "psek traversal (fold), per element" n
  (lambda () (sek-fold-left p fx+ 0)))
(measure "esek traversal (fold), per element" n
  (lambda () (sek-fold-left e fx+ 0)))
(measure "psek traversal (generator), per element" n
  (lambda ()
    (let ((g (sek->generator p)))
      (let loop ((acc 0))
        (let ((x (g))) (if (eof-object? x) acc (loop (fx+ acc x))))))))
(measure "psek traversal (iterator), per element" n
  (lambda ()
    (let ((it (sek-iterator p)))
      (let loop ((acc 0))
        (if (sek-iter-finished? it)
            acc
            (let ((x (sek-iter-get it))) (sek-iter-move! it) (loop (fx+ acc x))))))))
(measure "vector traversal, per element" n
  (lambda ()
    (let loop ((i 0) (acc 0))
      (if (fx= i n) acc (loop (fx+ i 1) (fx+ acc (vector-ref v i)))))))
(measure "list traversal, per element" n
  (lambda () (let loop ((l l) (acc 0)) (if (null? l) acc (loop (cdr l) (fx+ acc (car l)))))))

;; ------------------------------------------------------------ random access

(define m (vector-length indices))

(measure "psek ref at a random index" m
  (lambda () (do ((k 0 (fx+ k 1))) ((fx= k m)) (psek-ref p (vector-ref indices k)))))
(measure "esek ref at a random index" m
  (lambda () (do ((k 0 (fx+ k 1))) ((fx= k m)) (esek-ref e (vector-ref indices k)))))
(measure "vector ref at a random index" m
  (lambda () (do ((k 0 (fx+ k 1))) ((fx= k m)) (vector-ref v (vector-ref indices k)))))
(measure "esek set at a random index" m
  (lambda () (do ((k 0 (fx+ k 1))) ((fx= k m)) (esek-set! e (vector-ref indices k) k))))
(measure "psek set at a random index" m
  (lambda ()
    (let loop ((k 0) (q p))
      (when (fx< k m) (loop (fx+ k 1) (psek-set q (vector-ref indices k) k))))))

;; ---------------------------------------------------------- bulk operations

(measure "build-psek, per element" n (lambda () (build-psek n (lambda (i) i))))
(measure "list->esek, per element" n (lambda () (list->esek l)))
(measure "sek-map on a psek, per element" n (lambda () (sek-map p add1)))
(measure "sek-filter on a psek, per element" n (lambda () (sek-filter p even?)))

(receive (a b) (psek-split p (quotient n 2))
  (measure "psek append two halves" 1 (lambda () (psek-append a b))))
(measure "psek split at a random index" m
  (lambda () (do ((k 0 (fx+ k 1))) ((fx= k m)) (psek-split p (vector-ref indices k)))))
(measure "one esek change, then a snapshot" m
  (lambda ()
    (do ((k 0 (fx+ k 1))) ((fx= k m))
      (esek-push-back! e k)
      (esek-snapshot e)
      (esek-pop-back! e))))
