;;
;; The printed form of the library's values: sequences print as their
;; elements, iterators as their position, as in racket-sek.
;;

(define (show-sek s port)
  (let ((port (if (output-port? port) port (current-output-port))))
    (display (if (psek? s) "#<psek" "#<esek") port)
    (unless (fx= 0 (%sek-length s)) (display ":" port))
    (sek-for-each s (lambda (x) (display " " port) (write x port)))
    (display ">" port)))

;; Printed forms, as racket-sek prints for display and write.
(set-record-printer! psek-type (lambda (s port) (show-sek s port)))
(set-record-printer! esek-type (lambda (s port) (show-sek s port)))
(set-record-printer! sek-iterator-type
  (lambda (it port)
    (let ((c (siter-cursor it)))
      (display "#<sek-iterator:" port)
      (display (cur-index c) port)
      (display "/" port)
      (display (cur-wt c) port)
      (display ">" port))))
