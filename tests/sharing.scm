;;
;; Sharing makes long sequences cheap: a sequence appended to itself
;; doubles at the cost of one concatenation.  These tests double a
;; sequence up to the longest length the library allows, check that it is
;; still indexed correctly, and that every operation that would go past
;; the limit refuses -- before it empties any of its arguments.
;;

(define (sample-indices n)
  (append (list 0 1 (quotient n 2) (- n 2) (- n 1))
          (map (lambda (z) (modulo (* z 137687136247) n)) (iota 29 1))))

(define (check-doubled-elements s)
  (let ((n (psek-length s))
        (e (psek-edit s)))
    (every (lambda (i)
             (and (= (psek-ref s i) (modulo i 7))
                  (= (esek-ref e i) (modulo i 7))
                  (= (sek-iter-get (sek-iterator s i)) (modulo i 7))))
           (sample-indices n))
    (receive (a b) (psek-split s (quotient n 3))
      (and (= (+ (psek-length a) (psek-length b)) n)
           (= (psek-first b) (modulo (quotient n 3) 7))))))

(define sek-max-length
  (let loop ((n 1)) (if (fixnum? (* 2 n)) (loop (* 2 n)) n)))

(define (double-to-the-limit)
  (let loop ((s (psek 0 1 2 3 4 5 6)))
    (unless (check-doubled-elements s) (error 'sharing-tests "doubled elements" (psek-length s)))
    (if (> (* 2 (psek-length s)) sek-max-length)
        s
        (loop (psek-append s s)))))

;; Whether thunk raises the too-long error in the name of who.
(define (too-long? who thunk)
  (handle-exceptions exn
      (and ((condition-predicate 'bounds) exn)
           (eq? who (get-condition-property exn 'exn 'location))
           (equal? "resulting sequence would be too long"
                   (get-condition-property exn 'exn 'message)))
    (thunk)
    #f))

(test-group "sharing up to the length limit"
  (for-each
   (lambda (cfg)
     (configure! cfg)
     (test-group (cfg-name cfg)
       (let ((s (double-to-the-limit)))
         (test-assert (> (* 2 (psek-length s)) sek-max-length))
         (test-assert (too-long? 'psek-append (lambda () (psek-append s s))))
         ;; an ephemeral concatenation checks before it empties anything
         (let ((e (psek-edit s))
               (e2 (psek-edit s)))
           (test-assert (too-long? 'esek-append! (lambda () (esek-append! e s))))
           (test (psek-length s) (esek-length e))
           (test-assert (too-long? 'esek-concat! (lambda () (esek-concat! e e2))))
           (test (psek-length s) (esek-length e))
           (test (psek-length s) (esek-length e2))
           (test-assert (too-long? 'sek-append* (lambda () (sek-append* (esek e e2)))))
           (test (psek-length s) (esek-length e)))
         ;; a sequence exactly at the limit takes no more elements
         (let ((full (psek-append s (psek-take s (- sek-max-length (psek-length s))))))
           (test sek-max-length (psek-length full))
           (test-assert (check-doubled-elements full))
           (test-assert (too-long? 'sek-insert (lambda () (sek-insert full 0 'x))))))))
   '((2 2 0) (3 3 0) (5 3 2) (128 16 32)))
  (configure-default!))
