;;
;; Segments: the OCaml library's `Segment` module.
;;
;; A segment is a contiguous run of slots inside one of the vectors
;; that back a sequence: a vector, a start index, and a length.  A
;; chunk is a circular buffer, so it decomposes into at most two
;; segments.  An iterator hands out the run it is sitting on, and the
;; derived operations process it with a tight vector loop instead of
;; one iterator step per element.  A segment is a view into the
;; sequence and stays meaningful only as long as the iterator that
;; produced it does.
;;
;; Segments are internal to the library.
;;

(define-fast-record sek:segment
  (%make-segment vector start length)
  segment?
  (vector segment-vector)
  (start segment-start)
  (length segment-length))

;; The run must lie inside the vector, which the loops that read it rely
;; on.
(define (make-segment v start len)
  (unless (and (fx>= start 0) (fx>= len 0) (fx<= (fx+ start len) (vector-length v)))
    (inconsistent-structure))
  (%make-segment v start len))
