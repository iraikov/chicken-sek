;;
;; Test driver for the sek egg.
;;
;; Following section 4.2 of the paper, the randomized tests build long
;; scenarios over a pool of sequences that descend from one another, compare
;; every version against a list, and run the Appendix A validator after every
;; step.  They run at several chunk capacities, from 2 upwards, so that the
;; trees get deep and the cascading cases of push, pop, split and merge are
;; reached.
;;
;; Run with:  csi -s tests/run.scm
;;

(import scheme (chicken base) (chicken condition) (chicken format) (chicken port)
        (only (scheme base) vector-for-each exact-integer? eof-object)
        (only (chicken eval) module-environment)
        (only (chicken sort) sort)
        srfi-1 srfi-18 test
        (only yasos size show protocol) (prefix yasos-collections yc:)
        sek)

;; A deterministic generator, so that a failing seed can be replayed: a
;; 48-bit linear congruential generator, read from its high bits.
(define rng-state 1)
(define (random-seed! s) (set! rng-state s))
(define (random-int n)
  (set! rng-state (modulo (+ (* rng-state 25214903917) 11) 281474976710656))
  (modulo (quotient rng-state 131072) n))

;; The elements of a sequence as read by a generator, the streaming
;; traversal that the randomized tests compare with the others.
(define (stream->list s)
  (let ((g (sek->generator s)))
    (let loop ((acc '()))
      (let ((x (g)))
        (if (eof-object? x) (reverse acc) (loop (cons x acc)))))))

(define (range n) (iota n))

(define (as-list s) (if (psek? s) (psek->list s) (esek->list s)))

(define (validate s)
  (if (psek? s) (sek-validate-psek s) (sek-validate-esek s))
  s)

;; The settings the randomized tests run at: leaf capacity, node capacity,
;; short-sequence threshold.
(define configurations '((2 2 0) (3 2 2) (4 4 4) (8 4 6) (16 8 12) (128 16 32)))

(define (configure! cfg)
  (sek-configure! leaf-capacity: (car cfg)
                  node-capacity: (cadr cfg)
                  short-threshold: (caddr cfg)))

(define (configure-default!) (configure! '(128 16 32)))

(define (cfg-name cfg)
  (format "K=~a, node K=~a, T=~a" (car cfg) (cadr cfg) (caddr cfg)))

(include-relative "persistent.scm")
(include-relative "transient.scm")
(include-relative "generic.scm")
(include-relative "iterator.scm")
(include-relative "sharing.scm")
(include-relative "boundary.scm")
(include-relative "errors.scm")
(include-relative "examples.scm")
(include-relative "fuzz.scm")
(include-relative "threads.scm")

(test-exit)
