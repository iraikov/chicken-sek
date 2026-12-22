;;
;; A yasos-collections view of a sequence, and the printed form of the
;; library's values.
;;
;; The sequences themselves are records, so that their operations cost no
;; dispatch.  `sek->collection` wraps one in a yasos object that answers
;; the yasos-collections protocol by delegating to the record operations,
;; so that a sequence can be handed to code written against that
;; protocol.
;;
;; There are two kinds of view, one for each flavor.  Both answer the
;; read-only part of the protocol, and both are random-access: in
;; yasos-collections that means indexed `elt-ref`, which a sequence does
;; in O(log n).  Only the view of an ephemeral sequence implements
;; `elt-set!`.  The view of a persistent sequence leaves it out, so that
;; `protocol` does not list it and a call falls through to the protocol's
;; own "operation not supported" error, as for any read-only collection.
;;
;; The view of an ephemeral sequence sees its later updates.  Selections
;; (`elt-take`, `elt-drop`, `elt-slice`) return views of new sequences of
;; the same flavor.  `sek-collection-snapshot` and `sek-collection-edit`
;; move a view to the other flavor at the cost of `esek-snapshot` and
;; `psek-edit`.
;;

(define-predicate sek-collection?)
(define-predicate psek-collection?)
(define-predicate esek-collection?)
(define-operation (sek-collection-sequence c)
  (sek-type-error 'sek-collection-sequence "sek-collection" c))

;; A persistent view of the same elements: a snapshot of an ephemeral
;; view's sequence, which costs O(K) and leaves the sequence to copy its
;; chunks on its next updates, or the view itself if it is persistent.
(define-operation (sek-collection-snapshot c)
  (sek-type-error 'sek-collection-snapshot "sek-collection" c))

;; A new ephemeral view of the same elements, which shares chunks with
;; the original and copies each one on its first update, so that the two
;; never see each other's updates.
(define-operation (sek-collection-edit c)
  (sek-type-error 'sek-collection-edit "sek-collection" c))

(define (show-sek s port)
  (let ((port (if (output-port? port) port (current-output-port))))
    (display (if (psek? s) "#<psek" "#<esek") port)
    (unless (fx= 0 (%sek-length s)) (display ":" port))
    (sek-for-each s (lambda (x) (display " " port) (write x port)))
    (display ">" port)))

;; The read-only operations, shared by both kinds of view.
(define (read-only-view s)
  (operations ()
   ((sek-collection? self) #t)
   ((sek-collection-sequence self) s)
   ((collection? self) #t)
   ((random-access? self) #t)
   ((size self) (%sek-length s))
   ((gen-elts self) (make-sek-generator 'gen-elts s 'forward))
   ((gen-keys self)
    (let ((i 0)
          (n (%sek-length s)))
      (lambda ()
        (if (< i n)
            (let ((k i)) (set! i (+ i 1)) k)
            (eof-object)))))
   ((for-each-elt self proc) (sek-for-each s proc))
   ((for-each-key self proc)
    (do ((i 0 (+ i 1))) ((= i (%sek-length s)))
      (proc i)))
   ((elt-ref self i) (sek-ref s i))
   ((elt-take self n) (sek->collection (sek-take s n)))
   ((elt-drop self n) (sek->collection (sek-drop s n)))
   ((elt-slice self m n)
    (unless (and (natural? m) (natural? n) (<= m n))
      (sek-bounds-error 'elt-slice "bad slice bounds" m n))
    (sek->collection (sek-sub s m (- n m))))
   ((show self . args)
    (show-sek s (if (pair? args) (car args) (current-output-port))))))

(define (psek->collection p)
  (check-psek 'psek->collection p)
  (operations ((base (read-only-view p)))
   ((psek-collection? self) #t)
   ((sek-collection-snapshot self) self)
   ((sek-collection-edit self) (esek->collection (%psek-edit p)))))

(define (esek->collection e)
  (check-esek 'esek->collection e)
  (operations ((base (read-only-view e)))
   ((esek-collection? self) #t)
   ((elt-set! self i v) (esek-set! e i v))
   ((sek-collection-snapshot self) (psek->collection (esek-snapshot e)))
   ((sek-collection-edit self) (esek->collection (esek-copy e mode: 'share)))))

(define (sek->collection s)
  (cond
   ((psek? s) (psek->collection s))
   ((esek? s) (esek->collection s))
   (else (sek-type-error 'sek->collection "psek or esek" s))))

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
