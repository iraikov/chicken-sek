;;
;; sek-support: the one operation on a Sek sequence that must be atomic.
;;
;; A chunk of a Sek sequence is a view onto a *support*: a fixed-capacity
;; vector together with its occupied region, which starts at `head` and
;; holds `size` slots, taken modulo the capacity.  Several chunks may
;; share one support, each seeing a sub-range of the occupied region (see
;; src/chunk.scm, which defines the support record).
;;
;; A persistent push may extend a shared support in place, provided the
;; slot it fills lies outside every chunk's view: no chunk can observe
;; the change.  Two threads that hold persistent sequences sharing one
;; support may push at the same moment, so the test "the view ends where
;; the occupied region ends, and there is room" and the advance of the
;; region must happen as one step.  CHICKEN threads (SRFI-18) are
;; switched only at interrupt checks, so this module is compiled without
;; them: no thread switch can occur inside a claim.  The claimant then
;; writes the slot it was given; no other push can be given that slot.
;;
;; The claims read and write the support's fields by position, so that
;; the record itself can live in the main compilation unit, where its
;; accessors are inlined.  A support is a tagged vector (see
;; src/record.scm), laid out by `define-fast-record sek:support` in
;; src/chunk.scm:
;;
;;   slot 0  the record's tag
;;   slot 1  data   the vector of slots
;;   slot 2  head   index of the first occupied slot
;;   slot 3  size   number of occupied slots
;;   slot 4  cap    the length of data
;;
;; Copyright 2026 Ivan Raikov.
;;
;; This program is free software: you can redistribute it and/or modify
;; it under the terms of the GNU General Public License as published by
;; the Free Software Foundation, either version 3 of the License, or (at
;; your option) any later version.
;;

(module sek-support

  (support-claim-back! support-claim-front!)

  (import scheme (chicken base) (chicken fixnum))

  (declare (disable-interrupts))

  ;; Claim the slot just past the end of the occupied region for a view
  ;; that starts at view-head and holds view-size items.  The claim
  ;; succeeds when the view ends where the occupied region ends and the
  ;; support is not full; it returns the index of the claimed slot, or #f.
  (define (support-claim-back! s view-head view-size)
    (let ((k (vector-ref s 4))
          (n (vector-ref s 3)))
      (and (fx< n k)
           (let ((view-end (let ((i (fx+ view-head view-size)))
                             (if (fx< i k) i (fx- i k))))
                 (support-end (let ((i (fx+ (vector-ref s 2) n)))
                                (if (fx< i k) i (fx- i k)))))
             (and (fx= view-end support-end)
                  (begin
                    (vector-set! s 3 (fx+ n 1))
                    support-end))))))

  ;; Claim the slot just before the start of the occupied region for a
  ;; view that starts at view-head.  The claim succeeds when the view
  ;; starts where the occupied region starts and the support is not full.
  (define (support-claim-front! s view-head)
    (let ((k (vector-ref s 4))
          (n (vector-ref s 3))
          (h (vector-ref s 2)))
      (and (fx< n k)
           (fx= view-head h)
           (let ((i (if (fx= h 0) (fx- k 1) (fx- h 1))))
             (vector-set! s 2 i)
             (vector-set! s 3 (fx+ n 1))
             i))))

  )
