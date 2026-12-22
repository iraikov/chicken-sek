;;
;; The derived operations of the OCaml library's SEK signature.
;;
;; Everything here is written once, over iterators, and works on either
;; flavor of sequence.  Operations that build a sequence return the same
;; flavor as the sequence they were given, which is how the OCaml
;; library's two parallel modules collapse into one set of names.
;;
;; Traversal goes through segments rather than one element at a time: an
;; iterator hands out the whole contiguous run it is sitting on, and the
;; run is processed with a tight vector loop.
;;

(define (sek? v) (or (psek? v) (esek? v)))

(define-inline (%sek-length s)
  (if (psek? s) (rep-length (psek-rep s)) (%esek-length s)))

(define (sek-length s)
  (check-sek 'sek-length s)
  (%sek-length s))

(define (sek-empty? s)
  (check-sek 'sek-empty? s)
  (fx= 0 (%sek-length s)))

(define (sek-ref s i)
  (check-sek 'sek-ref s)
  (if (psek? s) (psek-ref/who 'sek-ref s i) (esek-ref/who 'sek-ref s i)))

(define (check-nonempty who s)
  (when (fx= 0 (%sek-length s))
    (sek-argument-error who "sequence is empty")))

(define (sek-first s)
  (check-sek 'sek-first s)
  (check-nonempty 'sek-first s)
  (sek-ref s 0))

(define (sek-last s)
  (check-sek 'sek-last s)
  (check-nonempty 'sek-last s)
  (sek-ref s (fx- (%sek-length s) 1)))

;; ---------------------------------------------------------- watched traversal

;; An update to an ephemeral sequence while a traversal hands its elements
;; to the caller's code would show through a run already read from.  So
;; each traversal here watches the sequence: before each element it checks
;; that the sequence has not been updated since the traversal began.
;; `watched` is the sequence to check, or #f for a persistent sequence or
;; when the checks are turned off.
(define (watched s)
  (and (esek? s) (check-iterator-validity?) s))

(define (birth-of w) (if w (esek-iterator-born! w) 0))

(define-syntax check-unchanged!
  (syntax-rules ()
    ((_ who w birth)
     (when w
       (unless (esek-unchanged? w birth)
         (raise-updated who))))))

;; The same check as a procedure, for traversals that step iterators one
;; element at a time.
(define (watch who s)
  (let ((w (watched s)))
    (if w
        (let ((birth (esek-iterator-born! w)))
          (lambda ()
            (unless (esek-unchanged? w birth)
              (raise-updated who))))
        void)))

;; The vector of a short persistent sequence, or #f.  A traversal walks it
;; directly: making an iterator costs more than reading a few elements.
(define (short-vector s)
  (and (psek? s)
       (let ((r (psek-rep s)))
         (and (rep-short? r) r))))

;; Fold over slots [o, e) of v, in direction d, running `check` before
;; each, binding x to the element and acc to the value of body for the
;; one before.
(define-syntax fold-run
  (syntax-rules ()
    ((_ v o e d ((acc init)) (x) check body ...)
     (if (eq? d 'forward)
         (let run ((j o) (acc init))
           (if (fx= j e)
               acc
               (begin
                 check
                 (run (fx+ j 1) (let ((x (vector-ref v j))) body ...)))))
         (let run ((j (fx- e 1)) (acc init))
           (if (fx< j o)
               acc
               (begin
                 check
                 (run (fx- j 1) (let ((x (vector-ref v j))) body ...)))))))))

;; The loop of `fold-elements` over the runs of an iterator.
(define-syntax fold-runs
  (syntax-rules ()
    ((_ it d ((acc init)) (x) check body ...)
     (let loop ((acc init))
       check
       (let ((sg (sek-iter-segment-and-jump*! it d)))
         (if (not sg)
             acc
             (let* ((v (segment-vector sg))
                    (o (segment-start sg))
                    (e (fx+ o (segment-length sg))))
               (loop (fold-run v o e d ((acc acc)) (x) check body ...)))))))))

;; Fold over the elements of s in direction dir, a run at a time.  The loop
;; is expanded three times: for a short persistent sequence, and with and
;; without the check, so that a sequence with nothing to watch pays
;; nothing for it.
(define-syntax fold-elements
  (syntax-rules ()
    ((_ who s dir ((acc init)) (x) body ...)
     (let* ((sq s)
            (d dir)
            (sv (short-vector sq)))
       (if sv
           (fold-run sv 0 (vector-length sv) d ((acc init)) (x) (void) body ...)
           (let ((w (watched sq))
                 (it (sek-iterator/dir sq d)))
             (if w
                 (let ((birth (esek-iterator-born! w)))
                   (fold-runs it d ((acc init)) (x) (check-unchanged! who w birth) body ...))
                 (fold-runs it d ((acc init)) (x) (void) body ...))))))))

;; The run an iterator is on: its vector, the slot of the current element,
;; and how many elements lie from there to the run's end in the direction
;; of travel.
(define (run-toward it d fwd?)
  (let* ((sg (sek-iter-segment it d))
         (o (segment-start sg))
         (n (segment-length sg)))
    (values (segment-vector sg) (if fwd? o (fx+ o (fx- n 1))) n)))

;; The same fold over two sequences at once: x and y are bound to the
;; elements at the same distance from the end the traversal starts at, and
;; the fold stops where the shorter sequence does.
(define-syntax fold-elements2
  (syntax-rules ()
    ((_ who s1 s2 dir ((acc init)) (x y) body ...)
     (let* ((d dir)
            (fwd? (eq? d 'forward))
            (step (if fwd? 1 -1))
            (w1 (watched s1))
            (birth1 (birth-of w1))
            (w2 (watched s2))
            (birth2 (birth-of w2))
            (it1 (sek-iterator/dir s1 d))
            (it2 (sek-iterator/dir s2 d)))
       (let loop ((acc init))
         (check-unchanged! who w1 birth1)
         (check-unchanged! who w2 birth2)
         (if (or (sek-iter-finished? it1) (sek-iter-finished? it2))
             acc
             (receive (v1 p1 n1) (run-toward it1 d fwd?)
               (receive (v2 p2 n2) (run-toward it2 d fwd?)
                 (let ((k (fxmin n1 n2)))
                   (let run ((j 0) (p1 p1) (p2 p2) (acc acc))
                     (check-unchanged! who w1 birth1)
                     (check-unchanged! who w2 birth2)
                     (if (fx= j k)
                         (begin
                           (sek-iter-jump! it1 d k)
                           (sek-iter-jump! it2 d k)
                           (loop acc))
                         (run (fx+ j 1) (fx+ p1 step) (fx+ p2 step)
                              (let ((x (vector-ref v1 p1))
                                    (y (vector-ref v2 p2)))
                                body ...)))))))))))))

;; ---------------------------------------------------------------- builders

;; Results are accumulated in a psek builder and handed over as the flavor
;; the caller started from.
(define (close-builder b like)
  (let ((r (psek-builder-close b)))
    (if (psek? like) r (%psek-edit r))))

;; Build a sequence shaped like `like` by walking s, running body for each
;; element with x bound to it and add! bound to a procedure that appends
;; to the result.
(define-syntax build-by-segments
  (syntax-rules ()
    ((_ who like s x add! body ...)
     (let* ((lk like)
            (sq s)
            (b (make-psek-builder))
            (add! (lambda (y) (psek-builder-add! b y))))
       (fold-elements who sq 'forward ((ignored #f)) (x) body ... #f)
       (close-builder b lk)))))

;; The same accumulation for the operations whose traversal is not a plain
;; forward walk of one sequence.
(define (build-from like xs-thunk)
  (let ((b (make-psek-builder)))
    (xs-thunk (lambda (x) (psek-builder-add! b x)))
    (close-builder b like)))

;; --------------------------------------------------------------- traversal

(define (sek-for-each s proc #!optional (dir 'forward))
  (check-sek 'sek-for-each s)
  (check-procedure 'sek-for-each proc)
  (check-direction 'sek-for-each dir)
  (fold-elements 'sek-for-each s dir ((ignored #f)) (x) (proc x) #f)
  (void))

;; The index rides along as the fold's accumulator.
(define (for-each/index who s proc dir)
  (if (eq? dir 'forward)
      (fold-elements who s 'forward ((i 0)) (x) (proc i x) (fx+ i 1))
      (fold-elements who s 'backward ((i (fx- (%sek-length s) 1))) (x) (proc i x) (fx- i 1)))
  (void))

(define (sek-for-each/index s proc #!optional (dir 'forward))
  (check-sek 'sek-for-each/index s)
  (check-procedure 'sek-for-each/index proc)
  (check-direction 'sek-for-each/index dir)
  (for-each/index 'sek-for-each/index s proc dir))

(define (sek-fold-left s proc init)
  (check-sek 'sek-fold-left s)
  (check-procedure 'sek-fold-left proc)
  (fold-elements 'sek-fold-left s 'forward ((acc init)) (x) (proc acc x)))

(define (sek-fold-right s proc init)
  (check-sek 'sek-fold-right s)
  (check-procedure 'sek-fold-right proc)
  (fold-elements 'sek-fold-right s 'backward ((acc init)) (x) (proc x acc)))

;; The elements as a generator: a procedure of no arguments that returns
;; the next element on each call, and an end-of-file object once the
;; elements are exhausted.  Like the other traversals, it raises if an
;; ephemeral sequence is updated before it is finished.
(define (make-sek-generator who s dir)
  (let* ((w (watched s))
         (birth (birth-of w))
         (sv (short-vector s))
         (it (and (not sv) (sek-iterator/dir s dir)))
         (fwd? (eq? dir 'forward))
         (step (if fwd? 1 -1))
         (v sv)
         (j (if (and sv (not fwd?)) (fx- (vector-length sv) 1) 0))
         (end (cond ((not sv) 0) (fwd? (vector-length sv)) (else -1))))
    (lambda ()
      (check-unchanged! who w birth)
      (let loop ()
        (if (fx= j end)
            (let ((sg (and it (sek-iter-segment-and-jump*! it dir))))
              (if (not sg)
                  (eof-object)
                  (let ((o (segment-start sg))
                        (k (segment-length sg)))
                    (set! v (segment-vector sg))
                    (if fwd?
                        (begin (set! j o) (set! end (fx+ o k)))
                        (begin (set! j (fx- (fx+ o k) 1)) (set! end (fx- o 1))))
                    (loop))))
            (let ((x (vector-ref v j)))
              (set! j (fx+ j step))
              x))))))

(define (sek->generator s #!optional (dir 'forward))
  (check-sek 'sek->generator s)
  (check-direction 'sek->generator dir)
  (make-sek-generator 'sek->generator s dir))

(define (sek->list s #!optional (dir 'forward))
  (check-sek 'sek->list s)
  (check-direction 'sek->list dir)
  ;; walking the other way builds the list without reversing it
  (fold-elements 'sek->list s (if (eq? dir 'forward) 'backward 'forward)
                 ((acc '())) (x) (cons x acc)))

(define (sek->vector s)
  (check-sek 'sek->vector s)
  (let ((v (make-vector (%sek-length s) #f)))
    (fold-elements 'sek->vector s 'forward ((i 0)) (x) (vector-set! v i x) (fx+ i 1))
    v))

;; --------------------------------------------------------------- searching

;; Search slots [o, e) of v in direction d, counting indices from i0;
;; `check` runs after each test, and `next` gets the index after the last.
(define-syntax search-run
  (syntax-rules ()
    ((_ v o e d i0 (x i) (hit test) check result next)
     (if (eq? d 'forward)
         (let run ((j o) (i i0))
           (if (fx= j e)
               (next i)
               (let* ((x (vector-ref v j)) (hit test))
                 check
                 (if hit result (run (fx+ j 1) (fx+ i 1))))))
         (let run ((j (fx- e 1)) (i i0))
           (if (fx< j o)
               (next i)
               (let* ((x (vector-ref v j)) (hit test))
                 check
                 (if hit result (run (fx- j 1) (fx- i 1))))))))))

;; Search the elements of s in direction dir a run at a time.  x is bound
;; to each element and i to its index; hit is bound to the value of test,
;; and the first time that is true the search returns result.  If it never
;; is, the search returns default.
(define-syntax search-elements
  (syntax-rules ()
    ((_ who s dir (x i) (hit test) result default)
     (let* ((sq s)
            (d dir)
            (sv (short-vector sq)))
       (if sv
           (let ((n (vector-length sv)))
             (search-run sv 0 n d (if (eq? d 'forward) 0 (fx- n 1))
                         (x i) (hit test) (void) result (lambda (i) default)))
           (let* ((w (watched sq))
                  (birth (birth-of w))
                  (it (sek-iterator/dir sq d)))
             (let loop ((i0 (if (eq? d 'forward) 0 (fx- (%sek-length sq) 1))))
               (check-unchanged! who w birth)
               (let ((sg (sek-iter-segment-and-jump*! it d)))
                 (if (not sg)
                     default
                     (let* ((v (segment-vector sg))
                            (o (segment-start sg))
                            (e (fx+ o (segment-length sg))))
                       (search-run v o e d i0 (x i) (hit test)
                                   (check-unchanged! who w birth) result loop)))))))))))

;; The search over two sequences at once, forward, pairing their elements
;; as `fold-elements2` does.
(define-syntax search-elements2
  (syntax-rules ()
    ((_ who s1 s2 (x y) (hit test) result default)
     (let* ((w1 (watched s1))
            (birth1 (birth-of w1))
            (w2 (watched s2))
            (birth2 (birth-of w2))
            (it1 (sek-iterator/dir s1 'forward))
            (it2 (sek-iterator/dir s2 'forward)))
       (let loop ()
         (check-unchanged! who w1 birth1)
         (check-unchanged! who w2 birth2)
         (if (or (sek-iter-finished? it1) (sek-iter-finished? it2))
             default
             (receive (v1 p1 n1) (run-toward it1 'forward #t)
               (receive (v2 p2 n2) (run-toward it2 'forward #t)
                 (let ((k (fxmin n1 n2)))
                   (let run ((j 0))
                     (if (fx= j k)
                         (begin
                           (sek-iter-jump! it1 'forward k)
                           (sek-iter-jump! it2 'forward k)
                           (loop))
                         (let* ((x (vector-ref v1 (fx+ p1 j)))
                                (y (vector-ref v2 (fx+ p2 j)))
                                (hit test))
                           (check-unchanged! who w1 birth1)
                           (check-unchanged! who w2 birth2)
                           (if hit result (run (fx+ j 1)))))))))))))))

;; The first element satisfying pred, or #f.  Use sek-find-index when an
;; element could itself be #f.
(define (sek-find s pred #!optional (dir 'forward))
  (check-sek 'sek-find s)
  (check-procedure 'sek-find pred)
  (check-direction 'sek-find dir)
  (search-elements 'sek-find s dir (x i) (hit (pred x)) x #f))

(define (find-index who s pred dir)
  (search-elements who s dir (x i) (hit (pred x)) i #f))

;; The index of the first (or last) element satisfying pred, or #f.
(define (sek-find-index s pred #!optional (dir 'forward))
  (check-sek 'sek-find-index s)
  (check-procedure 'sek-find-index pred)
  (check-direction 'sek-find-index dir)
  (find-index 'sek-find-index s pred dir))

;; The first true value of proc on an element, or #f.
(define (sek-find-map s proc #!optional (dir 'forward))
  (check-sek 'sek-find-map s)
  (check-procedure 'sek-find-map proc)
  (check-direction 'sek-find-map dir)
  (search-elements 'sek-find-map s dir (x i) (hit (proc x)) hit #f))

(define (sek-for-all? s pred)
  (check-sek 'sek-for-all? s)
  (check-procedure 'sek-for-all? pred)
  (search-elements 'sek-for-all? s 'forward (x i) (miss (not (pred x))) #f #t))

(define (exists who s pred)
  (search-elements who s 'forward (x i) (hit (pred x)) #t #f))

(define (sek-exists? s pred)
  (check-sek 'sek-exists? s)
  (check-procedure 'sek-exists? pred)
  (exists 'sek-exists? s pred))

(define (sek-member? s v #!optional (same? equal?))
  (check-sek 'sek-member? s)
  (check-procedure 'sek-member? same?)
  (exists 'sek-member? s (lambda (y) (same? v y))))

(define (sek-memq? s v)
  (check-sek 'sek-memq? s)
  (exists 'sek-memq? s (lambda (y) (eq? v y))))

;; `same?` receives the value searched for first.
(define (sek-index-of s v #!optional (same? equal?))
  (check-sek 'sek-index-of s)
  (check-procedure 'sek-index-of same?)
  (find-index 'sek-index-of s (lambda (x) (same? v x)) 'forward))

;; -------------------------------------------------------- binary traversal

(define (for-each2 who s1 s2 proc dir)
  (fold-elements2 who s1 s2 dir ((ignored #f)) (x y) (proc x y) #f)
  (void))

(define (sek-for-each2 s1 s2 proc #!optional (dir 'forward))
  (check-sek 'sek-for-each2 s1)
  (check-sek 'sek-for-each2 s2)
  (check-procedure 'sek-for-each2 proc)
  (check-direction 'sek-for-each2 dir)
  (for-each2 'sek-for-each2 s1 s2 proc dir))

(define (sek-fold-left2 s1 s2 proc init)
  (check-sek 'sek-fold-left2 s1)
  (check-sek 'sek-fold-left2 s2)
  (check-procedure 'sek-fold-left2 proc)
  (fold-elements2 'sek-fold-left2 s1 s2 'forward ((acc init)) (x y) (proc acc x y)))

;; As in the reference, where fold_right2 is iter2 backward: the two
;; sequences are paired from their last elements, so when the lengths
;; differ the longer one's extra elements at the front are left out.
(define (sek-fold-right2 s1 s2 proc init)
  (check-sek 'sek-fold-right2 s1)
  (check-sek 'sek-fold-right2 s2)
  (check-procedure 'sek-fold-right2 proc)
  (fold-elements2 'sek-fold-right2 s1 s2 'backward ((acc init)) (x y) (proc x y acc)))

(define (for-all2 who s1 s2 pred)
  (search-elements2 who s1 s2 (x y) (miss (not (pred x y))) #f #t))

(define (sek-for-all2? s1 s2 pred)
  (check-sek 'sek-for-all2? s1)
  (check-sek 'sek-for-all2? s2)
  (check-procedure 'sek-for-all2? pred)
  (for-all2 'sek-for-all2? s1 s2 pred))

(define (sek-exists2? s1 s2 pred)
  (check-sek 'sek-exists2? s1)
  (check-sek 'sek-exists2? s2)
  (check-procedure 'sek-exists2? pred)
  (search-elements2 'sek-exists2? s1 s2 (x y) (hit (pred x y)) #t #f))

(define (sek-equal? s1 s2 #!optional (same? equal?))
  (check-sek 'sek-equal? s1)
  (check-sek 'sek-equal? s2)
  (check-procedure 'sek-equal? same?)
  (and (fx= (%sek-length s1) (%sek-length s2))
       (for-all2 'sek-equal? s1 s2 same?)))

;; Whether s1 comes before s2 in lexicographic order: at the first position
;; where they differ s1's element is less, or s1 runs out first.  Elements
;; are ordered by less-than?, as in `sort`, and the order is strict.
(define (sek<? s1 s2 less-than?)
  (check-sek 'sek<? s1)
  (check-sek 'sek<? s2)
  (check-procedure 'sek<? less-than?)
  (let ((shorter? (fx< (%sek-length s1) (%sek-length s2))))
    (search-elements2 'sek<? s1 s2 (x y)
                      (order (cond
                              ((less-than? x y) 'before)
                              ((less-than? y x) 'after)
                              (else #f)))
                      (eq? order 'before)
                      shorter?)))

;; A hash code that agrees with `sek-equal?` under `equal?`.
(define (sek-hash s #!optional (hash-element equal?-hash))
  (check-sek 'sek-hash s)
  (check-procedure 'sek-hash hash-element)
  (let ((mask #xFFFFFF))
    (fold-elements 'sek-hash s 'forward ((h (fxand (%sek-length s) mask))) (x)
                   (fxand (fx+ (fx* h 31) (fxand (hash-element x) mask)) mask))))

;; --------------------------------------------------------------- producers

(define (sek-map s proc)
  (check-sek 'sek-map s)
  (check-procedure 'sek-map proc)
  (build-by-segments 'sek-map s s x add! (add! (proc x))))

(define (sek-map/index s proc)
  (check-sek 'sek-map/index s)
  (check-procedure 'sek-map/index proc)
  (build-from s (lambda (emit)
                  (for-each/index 'sek-map/index s (lambda (i x) (emit (proc i x))) 'forward))))

(define (sek-map2 s1 s2 proc)
  (check-sek 'sek-map2 s1)
  (check-sek 'sek-map2 s2)
  (check-procedure 'sek-map2 proc)
  (build-from s1 (lambda (emit)
                   (for-each2 'sek-map2 s1 s2 (lambda (x y) (emit (proc x y))) 'forward))))

(define (sek-filter s pred)
  (check-sek 'sek-filter s)
  (check-procedure 'sek-filter pred)
  (build-by-segments 'sek-filter s s x add! (when (pred x) (add! x))))

(define (sek-filter-map s proc)
  (check-sek 'sek-filter-map s)
  (check-procedure 'sek-filter-map proc)
  (build-by-segments 'sek-filter-map s s x add! (let ((y (proc x))) (when y (add! y)))))

(define (sek-partition s pred)
  (check-sek 'sek-partition s)
  (check-procedure 'sek-partition pred)
  (let ((yes (make-psek-builder))
        (no (make-psek-builder)))
    (fold-elements 'sek-partition s 'forward ((ignored #f)) (x)
                   (if (pred x) (psek-builder-add! yes x) (psek-builder-add! no x))
                   #f)
    (values (close-builder yes s) (close-builder no s))))

(define (sek-reverse s)
  (check-sek 'sek-reverse s)
  (build-from s (lambda (emit) (sek-for-each s emit 'backward))))

(define (sek-zip s1 s2)
  (check-sek 'sek-zip s1)
  (check-sek 'sek-zip s2)
  (sek-map2 s1 s2 cons))

(define (sek-unzip s)
  (check-sek 'sek-unzip s)
  (let ((as (make-psek-builder))
        (bs (make-psek-builder)))
    (sek-for-each s (lambda (p)
                      (unless (pair? p)
                        (sek-type-error 'sek-unzip "pair as element" p))
                      (psek-builder-add! as (car p))
                      (psek-builder-add! bs (cdr p))))
    (values (close-builder as s) (close-builder bs s))))

;; Concatenate a sequence of sequences.  On the ephemeral side this is a
;; fold of esek-append!, as in the reference library, so it empties every
;; sequence it is given, including the outer one; on the persistent side
;; nothing is consumed.  Every element is checked before any is consumed.
(define (sek-append* s)
  (check-sek 'sek-append* s)
  (let ((total (sek-fold-left
                s
                (lambda (n t)
                  (unless (sek? t) (sek-type-error 'sek-append* "sequence as element" t))
                  (when (eq? t s)
                    (sek-argument-error 'sek-append* "sequence contains itself"))
                  (+ n (%sek-length t)))
                0)))
    (unless (<= total max-length)
      (sek-bounds-error 'sek-append* "resulting sequence would be too long" total max-length))
    (if (psek? s)
        (build-from s (lambda (emit) (sek-for-each s (lambda (t) (sek-for-each t emit)))))
        (let ((acc (make-esek)))
          (sek-for-each s (lambda (t) (append-esek! 'sek-append* acc t 'back)))
          (%esek-clear! s)
          acc))))

(define (sek-append-map s proc)
  (check-sek 'sek-append-map s)
  (check-procedure 'sek-append-map proc)
  (build-from s (lambda (emit)
                  (fold-elements 'sek-append-map s 'forward ((ignored #f)) (x)
                                 (let ((t (proc x)))
                                   (unless (sek? t)
                                     (sek-type-error 'sek-append-map "sequence as result" t))
                                   (sek-for-each t emit))
                                 #f))))

;; ---------------------------------------------------------------- ordering

;; A stable sort, by way of a vector.  Given an ephemeral sequence it
;; returns a new one.
(define (sek-sort s less?)
  (check-sek 'sek-sort s)
  (check-procedure 'sek-sort less?)
  (let* ((v (sort! (sek->vector s) less?))
         (r (psek-build (vector-length v) (lambda (i) (vector-ref v i)))))
    (if (psek? s) r (%psek-edit r))))

;; Drop each element that is equal to the one before it, which removes
;; all duplicates when the sequence is sorted.
(define (sek-uniq s #!optional (same? equal?))
  (check-sek 'sek-uniq s)
  (check-procedure 'sek-uniq same?)
  (let ((b (make-psek-builder))
        (first? #t)
        (previous #f))
    (fold-elements 'sek-uniq s 'forward ((ignored #f)) (x)
                   (when (or first? (not (same? previous x)))
                     (psek-builder-add! b x))
                   (set! first? #f)
                   (set! previous x)
                   #f)
    (close-builder b s)))

;; Merge two sequences that are already sorted; on a tie the element from
;; s1 comes first, which makes the merge stable.
(define (sek-merge s1 s2 less?)
  (check-sek 'sek-merge s1)
  (check-sek 'sek-merge s2)
  (check-procedure 'sek-merge less?)
  (let ((unchanged1! (watch 'sek-merge s1))
        (unchanged2! (watch 'sek-merge s2))
        (b (make-psek-builder))
        (it1 (sek-iterator/dir s1 'forward))
        (it2 (sek-iterator/dir s2 'forward)))
    (define (drain it)
      (unless (sek-iter-finished? it)
        (psek-builder-add! b (sek-iter-get-and-move! it 'forward))
        (drain it)))
    (let loop ()
      (cond
       ((sek-iter-finished? it1) (drain it2))
       ((sek-iter-finished? it2) (drain it1))
       (else
        (let ((take-right? (less? (sek-iter-get it2) (sek-iter-get it1))))
          (unchanged1!)
          (unchanged2!)
          (psek-builder-add! b (sek-iter-get-and-move! (if take-right? it2 it1) 'forward))
          (loop)))))
    (close-builder b s1)))

;; ----------------------------------------------------------------- slicing

;; Add the size elements of s from start on to builder b, a run at a time.
(define (copy-range! b s start size)
  (unless (= size 0)
    (let ((it (sek-iterator-at-sentinel s 'front)))
      (sek-iter-reach! it start)
      (let loop ((remaining size))
        (unless (= remaining 0)
          (let* ((sg (sek-iter-segment it 'forward))
                 (k (fxmin remaining (segment-length sg)))
                 (v (segment-vector sg))
                 (o (segment-start sg)))
            (do ((j o (fx+ j 1))) ((fx= j (fx+ o k)))
              (psek-builder-add! b (vector-ref v j)))
            (sek-iter-jump! it 'forward k)
            (loop (fx- remaining k))))))))

(define (copy-slice s start size)
  (let ((b (make-psek-builder)))
    (copy-range! b s start size)
    (close-builder b s)))

;; The size elements starting at start.  A persistent sequence is sliced
;; by splitting, which shares its chunks; an ephemeral sequence is copied,
;; since splitting it would cost it the ownership of its chunks.
(define (sek-sub s start size)
  (check-sek 'sek-sub s)
  (let ((n (%sek-length s)))
    (unless (natural? start) (sek-type-error 'sek-sub "exact nonnegative integer" start))
    (unless (natural? size) (sek-type-error 'sek-sub "exact nonnegative integer" size))
    (unless (<= (+ start size) n)
      (sek-bounds-error 'sek-sub "slice outside the sequence" start size n))
    (if (psek? s)
        (psek-take (psek-drop s start) size)
        (copy-slice s start size))))

;; None of these modifies s; the in-place versions are esek-take! and
;; esek-drop!.
(define (sek-take s n)
  (check-sek 'sek-take s)
  (check-split-index 'sek-take (%sek-length s) n)
  (if (psek? s) (psek-take s n) (copy-slice s 0 n)))

(define (sek-drop s n)
  (check-sek 'sek-drop s)
  (check-split-index 'sek-drop (%sek-length s) n)
  (if (psek? s) (psek-drop s n) (copy-slice s n (fx- (%sek-length s) n))))

(define (sek-take-right s n)
  (check-sek 'sek-take-right s)
  (let ((len (%sek-length s)))
    (check-split-index 'sek-take-right len n)
    (sek-drop s (fx- len n))))

(define (sek-drop-right s n)
  (check-sek 'sek-drop-right s)
  (let ((len (%sek-length s)))
    (check-split-index 'sek-drop-right len n)
    (sek-take s (fx- len n))))

(define (sek-insert s i v)
  (check-sek 'sek-insert s)
  (let ((n (%sek-length s)))
    (check-split-index 'sek-insert n i)
    (check-append-length 'sek-insert n 1)
    (if (psek? s)
        (receive (before after) (psek-split s i)
          (append-psek 'sek-insert (psek-add before v) after))
        (let ((b (make-psek-builder)))
          (copy-range! b s 0 i)
          (psek-builder-add! b v)
          (copy-range! b s i (fx- n i))
          (close-builder b s)))))

(define (sek-delete s i)
  (check-sek 'sek-delete s)
  (let ((n (%sek-length s)))
    (check-index 'sek-delete n i)
    (if (psek? s)
        (append-psek 'sek-delete (psek-take s i) (psek-drop s (fx+ i 1)))
        (let ((b (make-psek-builder)))
          (copy-range! b s 0 i)
          (copy-range! b s (fx+ i 1) (fx- (fx- n i) 1))
          (close-builder b s)))))

(define (sek-copy s #!key (mode 'copy))
  (check-sek 'sek-copy s)
  (unless (memq mode '(copy share)) (sek-type-error 'sek-copy "'share or 'copy" mode))
  (if (psek? s) s (esek-copy s mode: mode)))

;; ------------------------------------------------------------- bulk writes

;; Overwrite the elements in [start, end) with x, through writable
;; segments, so the cost is O(size + K log n) rather than a descent per
;; element -- plus, for each chunk in the range shared with a snapshot,
;; the cost of taking ownership of it.
(define (esek-fill! e x #!optional (start 0) (end #f))
  (check-esek 'esek-fill! e)
  (let* ((n (%esek-length e))
         (stop (or end n)))
    (unless (and (natural? start) (natural? stop))
      (sek-type-error 'esek-fill! "exact nonnegative integer" (if (natural? start) stop start)))
    (unless (<= start stop n)
      (sek-bounds-error 'esek-fill! "range outside the sequence" start stop n))
    (unless (= start stop)
      (let ((it (sek-iterator-at-sentinel e 'front)))
        (sek-iter-reach! it start)
        (let loop ((remaining (- stop start)))
          (unless (= remaining 0)
            (let* ((sg (sek-iter-writable-segment it 'forward))
                   (k (fxmin remaining (segment-length sg)))
                   (o (segment-start sg)))
              (vector-fill! (segment-vector sg) x o (fx+ o k))
              (sek-iter-jump! it 'forward k)
              (loop (fx- remaining k)))))))))

;; Replace each element with the result of proc on it, in place; the
;; /index version passes the index as well.  proc runs between the writes
;; to one run, so after each call two things are checked: an update to e
;; raises, as in any traversal, and a snapshot of e -- which takes the
;; ownership of every chunk away from e -- sends the rest of the run
;; through the iterator, which copies the chunk.
(define (map-in-place! who e proc)
  (let ((it (sek-iterator/dir e 'forward)))
    (let loop ((i 0))
      (unless (sek-iter-finished? it)
        (let* ((sg (sek-iter-writable-segment it 'forward))
               (id (esek-id e))
               (v (segment-vector sg))
               (o (segment-start sg))
               (k (segment-length sg)))
          (let run ((j 0))
            (if (fx= j k)
                (begin
                  (sek-iter-jump! it 'forward k)
                  (loop (fx+ i k)))
                (let ((y (proc (fx+ i j) (vector-ref v (fx+ o j)))))
                  (cond
                   ((not (sek-iter-valid? it)) (raise-updated who))
                   ((eq? (esek-id e) id)
                    (vector-set! v (fx+ o j) y)
                    (run (fx+ j 1)))
                   (else
                    (sek-iter-jump! it 'forward j)
                    (sek-iter-set! it y)
                    (sek-iter-move! it 'forward)
                    (loop (fx+ i (fx+ j 1)))))))))))))

(define (esek-map! e proc)
  (check-esek 'esek-map! e)
  (check-procedure 'esek-map! proc)
  (map-in-place! 'esek-map! e (lambda (i x) (proc x))))

(define (esek-map/index! e proc)
  (check-esek 'esek-map/index! e)
  (check-procedure 'esek-map/index! proc)
  (map-in-place! 'esek-map/index! e proc))

;; Shaped like `vector-copy!`: the destination and its start, then the
;; source and the range of it to take.
(define (esek-copy! dst dst-start src #!optional (src-start 0) (src-end #f))
  (check-esek 'esek-copy! dst)
  (check-sek 'esek-copy! src)
  (let ((src-stop (or src-end (%sek-length src))))
    (for-each (lambda (n)
                (unless (natural? n) (sek-type-error 'esek-copy! "exact nonnegative integer" n)))
              (list dst-start src-start src-stop))
    (unless (and (<= src-start src-stop (%sek-length src))
                 (<= (+ dst-start (- src-stop src-start)) (%esek-length dst)))
      (sek-bounds-error 'esek-copy! "range outside a sequence" dst-start src-start src-stop))
    (let ((size (- src-stop src-start)))
      (unless (= size 0)
        ;; overlapping ranges of one sequence behave as if the source
        ;; were read first
        (let* ((source (if (eq? src dst) (esek-snapshot dst) src))
               (si (sek-iterator-at-sentinel source 'front))
               (di (sek-iterator-at-sentinel dst 'front)))
          (sek-iter-reach! si src-start)
          (sek-iter-reach! di dst-start)
          (let loop ((remaining size))
            (unless (= remaining 0)
              (let* ((dseg (sek-iter-writable-segment di 'forward))
                     (sseg (sek-iter-segment si 'forward))
                     (k (fxmin remaining (fxmin (segment-length dseg) (segment-length sseg))))
                     (so (segment-start sseg)))
                (vector-copy! (segment-vector dseg) (segment-start dseg)
                              (segment-vector sseg) so (fx+ so k))
                (sek-iter-jump! si 'forward k)
                (sek-iter-jump! di 'forward k)
                (loop (fx- remaining k))))))))))

;; ------------------------------------------------------------ construction

;; Build from a generator: a procedure of no arguments returning
;; successive elements and then an end-of-file object.  With n, take at
;; most the first n elements.
(define (generator->psek-builder who g n)
  (check-procedure who g)
  (unless (or (not n) (natural? n))
    (sek-type-error who "#f or exact nonnegative integer" n))
  (let ((b (make-psek-builder)))
    (let loop ((k 0))
      (unless (and n (>= k n))
        (let ((x (g)))
          (unless (eof-object? x)
            (psek-builder-add! b x)
            (loop (+ k 1))))))
    (psek-builder-close b)))

(define (generator->psek g #!optional (n #f))
  (generator->psek-builder 'generator->psek g n))

(define (generator->esek g #!optional (n #f))
  (%psek-edit (generator->psek-builder 'generator->esek g n)))

(define (check-build who n proc)
  (unless (natural? n) (sek-type-error who "exact nonnegative integer" n))
  (check-procedure who proc))

(define (build-psek n proc)
  (check-build 'build-psek n proc)
  (psek-build n proc))

(define (build-esek n proc)
  (check-build 'build-esek n proc)
  (esek-build n proc))

(define (make-psek n #!optional (v #f))
  (unless (natural? n) (sek-type-error 'make-psek "exact nonnegative integer" n))
  (psek-build n (lambda (_) v)))
