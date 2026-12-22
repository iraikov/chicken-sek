;;
;; Queues on Sek sequences, compared with the `queues` egg.
;;
;; The program runs one breadth-first search with each library, shows what
;; a persistent queue and a snapshot keep, and then times both libraries
;; on the same operations.  It needs the `queues` egg:
;;
;;   chicken-install queues
;;   csc -O3 examples/queue-demo.scm -o queue-demo && ./queue-demo [n]
;;
;; n, the length of the queues timed, defaults to 1000000.
;;

(import scheme
        (only (scheme base) list-copy)
        (chicken base)
        (chicken time)
        (chicken format)
        (chicken fixnum)
        (chicken process-context)
        (prefix queues q:)
        sek)

(include-relative "sek-queue.scm")

;; ------------------------------------------------- one search, two queues

;; The least number of moves from 1 to target, where a move takes x to
;; x + 1 or to 2x, by breadth-first search.  The queue is given as its four
;; operations, so that the same search runs on either library.
(define (moves-to target make add! remove! empty?)
  (let ((seen (make-vector (fx+ (fx* 2 target) 1) #f))
        (q (make)))
    (vector-set! seen 1 0)
    (add! q 1)
    (let loop ()
      (if (empty? q)
          #f
          (let* ((x (remove! q))
                 (d (vector-ref seen x)))
            (if (fx= x target)
                d
                (begin
                  (for-each (lambda (y)
                              (when (and (fx<= y (fx* 2 target))
                                         (not (vector-ref seen y)))
                                (vector-set! seen y (fx+ d 1))
                                (add! q y)))
                            (list (fx+ x 1) (fx* 2 x)))
                  (loop))))))))

(printf "Moves from 1 to 1000003, by breadth-first search:~%")
(printf "  queues egg: ~a~%"
        (moves-to 1000003 q:make-queue q:queue-add! q:queue-remove! q:queue-empty?))
(printf "  squeue:     ~a~%~%"
        (moves-to 1000003 make-squeue squeue-add! squeue-remove! squeue-empty?))

;; ------------------------------------------------ what persistence keeps

(let* ((q0 (list->fqueue '(a b c)))
       (q1 (fqueue-add q0 'd)))
  (receive (x q2) (fqueue-remove q1)
    (printf "A persistent queue keeps every version:~%")
    (printf "  q0 = ~s~%  q1 = (fqueue-add q0 'd) = ~s~%" (fqueue->list q0) (fqueue->list q1))
    (printf "  (fqueue-remove q1) = ~s and ~s~%~%" x (fqueue->list q2))))

(let* ((q (list->squeue '(1 2 3)))
       (s (squeue-snapshot q)))
  (squeue-add! q 4)
  (squeue-remove! q)
  (printf "A snapshot does not change with the queue:~%")
  (printf "  queue ~s, snapshot taken before the changes ~s~%~%"
          (squeue->list q) (fqueue->list s)))

;; ----------------------------------------------------------------- timing

(define n
  (let ((args (command-line-arguments)))
    (if (pair? args) (string->number (car args)) 1000000)))

;; Nanoseconds per operation of action, which performs ops operations, run
;; reps times.  setup, when given, builds the argument of each run outside
;; the timed part.
(define (time-per-op ops reps action #!optional (setup (lambda () #f)))
  (let loop ((r 0) (ms 0))
    (if (fx= r reps)
        (/ (* ms 1e6) (* reps ops))
        (let* ((arg (setup))
               (t0 (current-process-milliseconds)))
          (action arg)
          (loop (fx+ r 1) (+ ms (- (current-process-milliseconds) t0)))))))

(define (row name egg sek)
  (printf "~a~a ~a ~a~%"
          name (make-string (max 1 (- 38 (string-length name))) #\space)
          (pad (round egg)) (pad (round sek))))

(define (pad x)
  (let ((s (number->string (inexact->exact x))))
    (string-append (make-string (max 0 (- 12 (string-length s))) #\space) s)))

(define (filled-egg k)
  (let ((q (q:make-queue)))
    (do ((i 0 (fx+ i 1))) ((fx= i k) q) (q:queue-add! q i))))

(define (filled-sek k)
  (let ((q (make-squeue)))
    (do ((i 0 (fx+ i 1))) ((fx= i k) q) (squeue-add! q i))))

(printf "Nanoseconds per operation, queues of ~a elements:~%~%" n)
(printf "~a~a~a~a~%" "" (make-string 38 #\space) "  queues egg" "       squeue")

(row "add n, then remove n"
     (time-per-op (* 2 n) 3
       (lambda (_) (let ((q (q:make-queue)))
                     (do ((i 0 (fx+ i 1))) ((fx= i n)) (q:queue-add! q i))
                     (do ((i 0 (fx+ i 1))) ((fx= i n)) (q:queue-remove! q)))))
     (time-per-op (* 2 n) 3
       (lambda (_) (let ((q (make-squeue)))
                     (do ((i 0 (fx+ i 1))) ((fx= i n)) (squeue-add! q i))
                     (do ((i 0 (fx+ i 1))) ((fx= i n)) (squeue-remove! q))))))

(row "add and remove, at length 1000"
     (time-per-op (* 2 n) 3
       (lambda (q) (do ((i 0 (fx+ i 1))) ((fx= i n)) (q:queue-add! q i) (q:queue-remove! q)))
       (lambda () (filled-egg 1000)))
     (time-per-op (* 2 n) 3
       (lambda (q) (do ((i 0 (fx+ i 1))) ((fx= i n)) (squeue-add! q i) (squeue-remove! q)))
       (lambda () (filled-sek 1000))))

(row "length"
     (let ((q (filled-egg n)))
       (time-per-op n 3 (lambda (_) (do ((i 0 (fx+ i 1))) ((fx= i n)) (q:queue-length q)))))
     (let ((q (filled-sek n)))
       (time-per-op n 3 (lambda (_) (do ((i 0 (fx+ i 1))) ((fx= i n)) (squeue-length q))))))

(row "to a list, per element"
     (let ((q (filled-egg n))) (time-per-op n 3 (lambda (_) (q:queue->list q))))
     (let ((q (filled-sek n))) (time-per-op n 3 (lambda (_) (squeue->list q)))))

(define mid (quotient n 2))

(row "element in the middle"
     (let ((q (filled-egg n)))
       (time-per-op 1 10 (lambda (_) (list-ref (q:queue->list q) mid))))
     (let ((q (filled-sek n)))
       (time-per-op 100000 3 (lambda (_) (do ((i 0 (fx+ i 1))) ((fx= i 100000)) (squeue-ref q mid))))))

;; Joining moves every element of the second queue to the back of the
;; first.  The queues egg has no join, so its elements move one by one.
;; The sek queues are fresh editable copies of two persistent halves,
;; which costs constant time and is counted.
(define half-egg (let loop ((i (fx- mid 1)) (acc '())) (if (fx< i 0) acc (loop (fx- i 1) (cons i acc)))))

(row "join two queues of n/2"
     (time-per-op 1 5
       (lambda (qs) (let ((a (car qs)) (b (cdr qs)))
                      (let loop () (unless (q:queue-empty? b) (q:queue-add! a (q:queue-remove! b)) (loop)))))
       (lambda () (cons (q:list->queue (list-copy half-egg)) (q:list->queue (list-copy half-egg)))))
     (let ((pa (squeue-snapshot (filled-sek mid)))
           (pb (squeue-snapshot (filled-sek mid))))
       (time-per-op 10000 3
         (lambda (_) (do ((i 0 (fx+ i 1))) ((fx= i 10000))
                       (squeue-append! (fqueue-edit pa) (fqueue-edit pb)))))))

;; A copy that later changes to the queue do not affect: the queues egg
;; copies the elements; a snapshot shares them.  One element is added
;; before each copy, so that the snapshot has something new to record.
(row "add one, then an immutable copy"
     (let ((q (filled-egg n)))
       (time-per-op 1 10 (lambda (_) (q:queue-add! q 0) (q:list->queue (q:queue->list q)))))
     (let ((q (filled-sek n)))
       (time-per-op 100000 3 (lambda (_) (do ((i 0 (fx+ i 1))) ((fx= i 100000))
                                           (squeue-add! q i) (squeue-snapshot q))))))
