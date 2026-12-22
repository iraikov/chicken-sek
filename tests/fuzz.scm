;;
;; Random calls to every public procedure, with arguments of every kind in
;; every position.
;;
;; The library is compiled without CHICKEN's own checks, so it is safe only
;; if every public procedure checks what it is given.  Each call here must
;; return, or raise one of the library's conditions, or fail inside one of
;; the procedures it was given (such as `car` applied to a number, or a
;; callback called with the wrong number of arguments): anything else is a
;; value that reached the unchecked code.  A missing check that let a bad
;; value through could also crash the run.  The procedures are listed with
;; the numbers of arguments they take, so that every call gets past the
;; argument count; sek-configure! and sek-check-block-copy are left out.
;;

(define fuzz-procedures
  '((build-esek 2) (build-psek 2) (esek 0 1 2 3) (esek->collection 1)
    (esek->list 1) (esek->vector 1) (esek-add! 2) (esek-append! 2 3)
    (esek-assign! 2) (esek-carve! 2 3) (esek-clear! 1) (esek-collection? 1)
    (esek-concat! 2) (esek-cons! 2) (esek-copy 1 2 3 4) (esek-copy! 3 4 5)
    (esek-drop! 2 3) (esek-empty? 1) (esek-fill! 2 3 4) (esek-first 1)
    (esek-for-each 2) (esek-last 1) (esek-length 1) (esek-map! 2)
    (esek-map/index! 2) (esek-pop-back! 1) (esek-pop-front! 1)
    (esek-push-back! 2) (esek-push-front! 2) (esek-ref 2) (esek-set! 3)
    (esek-snapshot 1) (esek-snapshot-and-clear! 1) (esek-split! 2)
    (esek-take! 2 3) (esek? 1) (generator->esek 1 2) (generator->psek 1 2)
    (list->esek 1) (list->psek 1) (make-esek 0 1 2) (make-psek 1 2)
    (psek 0 1 2 3) (psek->collection 1) (psek->list 1) (psek->vector 1)
    (psek-add 2) (psek-append 2) (psek-collection? 1) (psek-cons 2)
    (psek-drop 2) (psek-edit 1) (psek-empty? 1) (psek-first 1)
    (psek-for-each 2) (psek-last 1) (psek-length 1) (psek-map 2)
    (psek-pop-back 1) (psek-pop-front 1) (psek-push-back 2)
    (psek-push-front 2) (psek-ref 2) (psek-set 3) (psek-split 2)
    (psek-take 2) (psek? 1) (sek->collection 1) (sek->generator 1 2)
    (sek->list 1 2) (sek->vector 1) (sek-append* 1) (sek-append-map 2)
    (sek-collection-edit 1) (sek-collection-sequence 1)
    (sek-collection-snapshot 1) (sek-collection? 1) (sek-copy 1 2 3 4)
    (sek-delete 2) (sek-drop 2) (sek-drop-right 2) (sek-empty? 1)
    (sek-equal? 2 3) (sek-exists2? 3) (sek-exists? 2) (sek-filter 2)
    (sek-filter-map 2) (sek-find 2 3) (sek-find-index 2 3) (sek-find-map 2 3)
    (sek-first 1) (sek-fold-left 3) (sek-fold-left2 4) (sek-fold-right 3)
    (sek-fold-right2 4) (sek-for-all2? 3) (sek-for-all? 2) (sek-for-each 2 3)
    (sek-for-each/index 2 3) (sek-for-each2 3 4) (sek-hash 1 2)
    (sek-index-of 2 3) (sek-insert 3) (sek-iter-check 1)
    (sek-iter-finished? 1) (sek-iter-get 1) (sek-iter-index 1)
    (sek-iter-move! 1 2) (sek-iter-reach! 2) (sek-iter-set! 2) (sek-iter? 1)
    (sek-iterator 1 2) (sek-last 1) (sek-length 1) (sek-map 2)
    (sek-map/index 2) (sek-map2 3) (sek-member? 2 3) (sek-memq? 2)
    (sek-merge 3) (sek-partition 2) (sek-ref 2) (sek-reverse 1) (sek-sort 2)
    (sek-sub 3) (sek-take 2) (sek-take-right 2) (sek-uniq 1 2) (sek-unzip 1)
    (sek-validate-esek 1) (sek-validate-psek 1) (sek-zip 2) (sek<? 3)
    (sek? 1) (vector->psek 1)))

(define (fuzz-pool)
  (vector 0 1 2 3 -1 7 300 1.5 (expt 2 70) 'x 'front 'back 'forward 'backward
          'share 'copy mode: "s" '() '(1 2 3) (vector 1 2 3) #f #t
          (psek 1 2 3) empty-psek (list->psek (range 300))
          (esek 1 2 3) (make-esek) (list->esek (range 300))
          (sek-iterator (psek 1 2 3)) (sek-iterator (list->esek (range 300)) 5)
          (lambda (x) x) (lambda (x y) (list x y)) car eof-object
          (sek->collection (psek 1 2))))

;; An error that a procedure from the pool raised itself.
(define (callback-error? e)
  (let ((message ((condition-property-accessor 'exn 'message) e))
        (location ((condition-property-accessor 'exn 'location) e)))
    (or (and (string? message)
             (string=? (substring message 0 (min 18 (string-length message)))
                       "bad argument count"))
        (eq? location 'car))))

(test-group "random calls to every public procedure"
  (random-seed! 4242)
  (let ((env (module-environment 'sek))
        (n (length fuzz-procedures))
        (stray '()))
    (do ((k 0 (+ k 1))) ((= k 5000))
      (let* ((entry (list-ref fuzz-procedures (random-int n)))
             (arities (cdr entry))
             (argc (list-ref arities (random-int (length arities))))
             (pool (fuzz-pool))
             (args (let loop ((j 0) (acc '()))
                     (if (= j argc)
                         acc
                         (loop (+ j 1) (cons (vector-ref pool (random-int (vector-length pool))) acc)))))
             (proc (eval (car entry) env)))
        (handle-exceptions e
            (unless (or (sek-usage-error? e) (sek-error? e)
                        (and ((condition-predicate 'exn) e) (callback-error? e)))
              (set! stray (cons (car entry) stray)))
          (apply proc args))))
    (test "no error from outside the library and its callers" '() (reverse stray))))
