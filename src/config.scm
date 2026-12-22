;;
;; Tunable settings, and the conditions the library raises.
;;
;; Chargueraud & Pottier, ICFP 2026, section 4.1: the chunk capacity may
;; depend on the depth at which the chunk appears.  Their defaults are
;; 128 at the leaves and 16 at internal nodes, with a threshold of 32 for
;; the vector representation of short persistent sequences (section 3.5).
;;
;; The settings are global and must be chosen before any sequence is
;; built: mixing capacities within one structure breaks the density
;; invariant.  `sek-configure!` exists so that the tests can use small
;; capacities and reach deep trees.
;;

;; (chicken fixnum) has no absolute value.
(define-inline (fxabs x) (if (fx< x 0) (fxneg x) x))

(define leaf-cap 128)
(define node-cap 16)
(define thresh 32)

;; Should a slot that becomes logically empty be overwritten?  Leaving it
;; alone saves one write but lets the garbage collector retain a value
;; that the sequence no longer holds.
(define overwrite? #t)

;; Should the use of an invalidated iterator be detected?  This costs a
;; version comparison per iterator operation.
(define checking? #t)

(define-inline (leaf-capacity) leaf-cap)
(define-inline (node-capacity) node-cap)
(define-inline (short-threshold) thresh)
(define-inline (overwrite-empty-slots?) overwrite?)
(define-inline (check-iterator-validity?) checking?)

;; A chunk that holds items of depth d has capacity (capacity-at d).
;; Depth 0 items are the sequence's own elements; depth d+1 items are
;; chunks of depth d items.
(define-inline (capacity-at d)
  (if (fx= d 0) leaf-cap node-cap))

;; The largest weight an item of depth d can have is the product of the
;; capacities of the levels below it.  A chunk all of whose items have
;; that weight is "packed" (section 3.2) and is indexed by a division
;; instead of a scan.  The table holds the weight only where a full chunk
;; of such items weighs a fixnum, and #f elsewhere.  A second table holds
;; the base-2 logarithm of that weight when it is a power of two, so that
;; the division becomes a shift.
(define miw-depth 62)
(define miw-cache (make-vector miw-depth #f))
(define miw-shift-cache (make-vector miw-depth #f))

(define (exact-log2 n)
  (and (positive? n)
       (zero? (bitwise-and n (- n 1)))
       (let loop ((n n) (k 0))
         (if (= n 1) k (loop (arithmetic-shift n -1) (+ k 1))))))

(define (recompute-max-item-weights!)
  (do ((d 0 (+ d 1))) ((= d miw-depth))
    (let* ((w (if (= d 0) 1 (* leaf-cap (expt node-cap (- d 1)))))
           (ok? (fixnum? (* (capacity-at d) w))))
      (vector-set! miw-cache d (and ok? w))
      (vector-set! miw-shift-cache d (and ok? (exact-log2 w)))
      (vector-set! miw-fixnum-cache d (if ok? w 0))
      (vector-set! miw-fixnum-shift-cache d (or (and ok? (exact-log2 w)) -1)))))

;; The same tables with a fixnum in every entry, for the search in
;; src/chunk.scm, whose tests must not be conditionals themselves: the
;; weight, or 0 where there is none, and the shift, or -1 where the weight
;; is not a power of two.  A chunk is packed when its weight is its
;; length times the entry; with an entry of 0 only an empty chunk would
;; pass, and no search looks into an empty chunk.
(define miw-fixnum-cache (make-vector miw-depth 0))
(define miw-fixnum-shift-cache (make-vector miw-depth -1))

(define-inline (packed-weight-or-0 d)
  (if (fx< d miw-depth) (vector-ref miw-fixnum-cache d) 0))

(define-inline (packed-shift-or-neg d)
  (if (fx< d miw-depth) (vector-ref miw-fixnum-shift-cache d) -1))

(define-inline (packed-item-weight d)
  (and (fx< d miw-depth) (vector-ref miw-cache d)))

(define-inline (packed-item-shift d)
  (and (fx< d miw-depth) (vector-ref miw-shift-cache d)))

;; The longest sequence a concatenation may build: the largest power of
;; two that is a fixnum.  Sharing makes long sequences cheap -- a
;; sequence appended to itself doubles at the cost of one concatenation
;; -- and lengths and weights are added with fixnum operations.
(define max-length
  (let loop ((n 1))
    (if (fixnum? (* 2 n)) (loop (* 2 n)) n)))

;; The largest capacity accepted by `sek-configure!`.
(define max-capacity (- (expt 2 30) 1))

(define (sek-configure! #!key
                        (leaf-capacity leaf-cap)
                        (node-capacity node-cap)
                        (short-threshold thresh)
                        (overwrite-empty-slots? overwrite?)
                        (check-iterator-validity? checking?))
  (unless (and (exact-integer? leaf-capacity)
               (<= 2 leaf-capacity max-capacity))
    (sek-type-error 'sek-configure! "leaf capacity in [2, 2^30)" leaf-capacity))
  (unless (and (exact-integer? node-capacity)
               (<= 2 node-capacity max-capacity))
    (sek-type-error 'sek-configure! "node capacity in [2, 2^30)" node-capacity))
  (unless (and (exact-integer? short-threshold)
               (<= 0 short-threshold leaf-capacity))
    (sek-type-error 'sek-configure! "threshold in [0, leaf-capacity]"
                    short-threshold))
  (set! leaf-cap leaf-capacity)
  (set! node-cap node-capacity)
  (set! thresh short-threshold)
  (set! overwrite? (and overwrite-empty-slots? #t))
  (set! checking? (and check-iterator-validity? #t))
  (recompute-max-item-weights!))

(recompute-max-item-weights!)

;; ------------------------------------------------------------- conditions

;; Every condition is an `exn`, with one more kind that says what went
;; wrong:
;;
;;   type       an argument of the wrong kind
;;   bounds     an index or a range outside the sequence
;;   arguments  any other misuse: an empty sequence, an invalidated
;;              iterator, a sequence updated during its own traversal
;;   sek        the structure itself is inconsistent, which only a bug or
;;              a data race on an ephemeral sequence can cause
;;
;; Every condition the library raises also carries the kind `sek-usage`
;; or `sek`, so that callers can tell them from other errors.
(define (sek-raise kinds who msg args)
  (abort
   (apply make-composite-condition
          (make-property-condition 'exn 'message msg 'arguments args 'location who)
          (map make-property-condition kinds))))

(define (sek-type-error who expected value)
  (sek-raise '(type sek-usage) who
             (string-append "bad argument type - expected " expected)
             (list value)))

(define (sek-bounds-error who msg . args)
  (sek-raise '(bounds sek-usage) who msg args))

(define (sek-argument-error who msg . args)
  (sek-raise '(arguments sek-usage) who msg args))

(define (inconsistent-structure)
  (sek-raise '(sek) 'sek
             "the sequence's structure is inconsistent; was an ephemeral sequence updated by two threads at once?"
             '()))

(define (sek-check-failure msg . args)
  (sek-raise '(sek) 'sek (string-append "invariant violated: " msg) args))

(define sek-error? (condition-predicate 'sek))
(define sek-usage-error? (condition-predicate 'sek-usage))

;; Checks shared by every entry point.
(define (check-procedure who p)
  (unless (procedure? p) (sek-type-error who "procedure" p)))

(define (check-direction who d)
  (unless (or (eq? d 'forward) (eq? d 'backward))
    (sek-type-error who "'forward or 'backward" d)))

(define (check-side who side)
  (unless (or (eq? side 'front) (eq? side 'back))
    (sek-type-error who "'front or 'back" side)))

;; Lengths are at most max-length, so the test needs no addition that
;; could overflow a fixnum.
(define-inline (append-length-ok? n1 n2) (fx<= n1 (fx- max-length n2)))

(define (append-length-error who n1 n2)
  (sek-bounds-error who "resulting sequence would be too long" n1 n2 max-length))

(define (check-append-length who n1 n2)
  (unless (append-length-ok? n1 n2) (append-length-error who n1 n2)))

(define (natural? n) (and (exact-integer? n) (>= n 0)))

;; A length a caller asks for: an exact nonnegative integer no greater than
;; the longest sequence the library builds.  Longer ones are refused before
;; anything is built, rather than when the memory runs out.
(define (check-length who n)
  (unless (natural? n) (sek-type-error who "exact nonnegative integer" n))
  (unless (<= n max-length)
    (sek-bounds-error who "length exceeds the longest sequence allowed" n max-length)))
