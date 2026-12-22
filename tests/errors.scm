;;
;; Every public operation checks its arguments, and an error names the
;; operation the caller called.  CHICKEN cannot test a procedure's arity
;; reliably, so a callback is checked to be a procedure and no more; the
;; racket-sek tests that pass a callback of the wrong arity have no
;; counterpart here.
;;

;; The location of the condition raised by thunk, or 'no-error.
(define (blamed-by thunk)
  (handle-exceptions exn
      (if (sek-usage-error? exn)
          (get-condition-property exn 'exn 'location)
          (list 'not-a-sek-condition exn))
    (thunk)
    'no-error))

(define-syntax raises/who
  (syntax-rules ()
    ((_ who expr) (test (symbol->string 'who) 'who (blamed-by (lambda () expr))))))

(define-syntax raises
  (syntax-rules ()
    ((_ expr) (test-assert (symbol->string (car 'expr))
                (not (eq? 'no-error (blamed-by (lambda () expr))))))))

;; Each exported operation whose first argument is a sequence or an
;; iterator, with harmless fillers for the rest.
(define first-argument-checks
  (list
   (list 'psek-empty? psek-empty?) (list 'psek-length psek-length)
   (list 'psek-cons psek-cons 0) (list 'psek-add psek-add 0)
   (list 'psek-pop-front psek-pop-front) (list 'psek-pop-back psek-pop-back)
   (list 'psek-first psek-first) (list 'psek-last psek-last)
   (list 'psek-ref psek-ref 0) (list 'psek-set psek-set 0 0)
   (list 'psek-append psek-append empty-psek) (list 'psek-split psek-split 0)
   (list 'psek-take psek-take 0) (list 'psek-drop psek-drop 0)
   (list 'psek->list psek->list) (list 'psek->vector psek->vector)
   (list 'psek-for-each psek-for-each void) (list 'psek-map psek-map values)
   (list 'psek-edit psek-edit)
   (list 'esek-empty? esek-empty?) (list 'esek-length esek-length)
   (list 'esek-cons! esek-cons! 0) (list 'esek-add! esek-add! 0)
   (list 'esek-pop-front! esek-pop-front!) (list 'esek-pop-back! esek-pop-back!)
   (list 'esek-first esek-first) (list 'esek-last esek-last)
   (list 'esek-ref esek-ref 0) (list 'esek-set! esek-set! 0 0)
   (list 'esek-append! esek-append! empty-psek) (list 'esek-concat! esek-concat! (make-esek))
   (list 'esek-split! esek-split! 0) (list 'esek-carve! esek-carve! 0)
   (list 'esek-take! esek-take! 0) (list 'esek-drop! esek-drop! 0)
   (list 'esek-clear! esek-clear!) (list 'esek-assign! esek-assign! (make-esek))
   (list 'esek->list esek->list) (list 'esek->vector esek->vector)
   (list 'esek-for-each esek-for-each void)
   (list 'esek-snapshot esek-snapshot) (list 'esek-snapshot-and-clear! esek-snapshot-and-clear!)
   (list 'esek-copy esek-copy)
   (list 'sek-iterator sek-iterator)
   (list 'sek-iter-index sek-iter-index) (list 'sek-iter-finished? sek-iter-finished?)
   (list 'sek-iter-get sek-iter-get) (list 'sek-iter-move! sek-iter-move!)
   (list 'sek-iter-reach! sek-iter-reach! 0) (list 'sek-iter-set! sek-iter-set! 0)
   (list 'sek-length sek-length) (list 'sek-empty? sek-empty?)
   (list 'sek-ref sek-ref 0) (list 'sek-first sek-first) (list 'sek-last sek-last)
   (list 'sek->generator sek->generator) (list 'sek-for-each sek-for-each void)
   (list 'sek-for-each/index sek-for-each/index void)
   (list 'sek-fold-left sek-fold-left cons 0) (list 'sek-fold-right sek-fold-right cons 0)
   (list 'sek-find sek-find odd?) (list 'sek-find-index sek-find-index odd?)
   (list 'sek-find-map sek-find-map odd?) (list 'sek-for-all? sek-for-all? odd?)
   (list 'sek-exists? sek-exists? odd?) (list 'sek-member? sek-member? 0)
   (list 'sek-memq? sek-memq? 0) (list 'sek->list sek->list) (list 'sek->vector sek->vector)
   (list 'sek-equal? sek-equal? empty-psek) (list 'sek<? sek<? empty-psek <)
   (list 'sek-hash sek-hash)
   (list 'sek-for-each2 sek-for-each2 empty-psek void)
   (list 'sek-fold-left2 sek-fold-left2 empty-psek list 0)
   (list 'sek-fold-right2 sek-fold-right2 empty-psek list 0)
   (list 'sek-for-all2? sek-for-all2? empty-psek eq?)
   (list 'sek-exists2? sek-exists2? empty-psek eq?)
   (list 'sek-map sek-map values) (list 'sek-map/index sek-map/index cons)
   (list 'sek-map2 sek-map2 empty-psek cons) (list 'sek-filter sek-filter odd?)
   (list 'sek-filter-map sek-filter-map odd?) (list 'sek-partition sek-partition odd?)
   (list 'sek-reverse sek-reverse) (list 'sek-zip sek-zip empty-psek)
   (list 'sek-unzip sek-unzip) (list 'sek-append* sek-append*)
   (list 'sek-append-map sek-append-map values) (list 'sek-sort sek-sort <)
   (list 'sek-uniq sek-uniq) (list 'sek-merge sek-merge empty-psek <)
   (list 'sek-sub sek-sub 0 0) (list 'sek-take sek-take 0) (list 'sek-drop sek-drop 0)
   (list 'sek-take-right sek-take-right 0) (list 'sek-drop-right sek-drop-right 0)
   (list 'sek-insert sek-insert 0 0) (list 'sek-delete sek-delete 0)
   (list 'sek-index-of sek-index-of 0) (list 'sek-copy sek-copy)
   (list 'esek-fill! esek-fill! 0) (list 'esek-copy! esek-copy! 0 empty-psek)
   (list 'esek-map! esek-map! values) (list 'esek-map/index! esek-map/index! cons)
   (list 'sek->collection sek->collection)
   (list 'psek->collection psek->collection) (list 'esek->collection esek->collection)
   (list 'sek-collection-sequence sek-collection-sequence)
   (list 'sek-collection-snapshot sek-collection-snapshot)
   (list 'sek-collection-edit sek-collection-edit)
   (list 'sek-validate-psek sek-validate-psek) (list 'sek-validate-esek sek-validate-esek)
   (list 'sek-iter-check sek-iter-check)))

(define bad-values (list 7 '(1 2) (vector 1 2) "s"))

(test-group "every operation checks its first argument"
  (for-each
   (lambda (entry)
     (let ((name (car entry))
           (proc (cadr entry))
           (rest (cddr entry)))
       (test (symbol->string name)
             (map (lambda (bad) name) bad-values)
             (map (lambda (bad) (blamed-by (lambda () (apply proc bad rest)))) bad-values))))
   first-argument-checks))

(test-group "indices and ranges"
  (let ((p (psek 1 2 3))
        (e (esek 1 2 3)))
    (for-each
     (lambda (i)
       (raises (psek-ref p i))
       (raises (esek-ref e i))
       (raises (sek-ref p i))
       (raises (psek-set p i 0))
       (raises (esek-set! e i 0)))
     (list -1 3 4 100 'x 1.5 (expt 2 70)))
    ;; split, take and drop accept the length itself but nothing beyond it
    (test '(1 2 3) (psek->list (psek-take p 3)))
    (test '() (psek->list (psek-drop p 3)))
    (for-each
     (lambda (i)
       (raises (psek-split p i))
       (raises (psek-take p i))
       (raises (psek-drop p i)))
     (list -1 4 100 'x))
    (for-each
     (lambda (se) (raises (sek-sub p (car se) (cadr se))))
     '((0 4) (2 2) (-1 1) (1 -1) (4 0)))
    (test-assert ((condition-predicate 'bounds)
                  (handle-exceptions exn exn (psek-ref p 3))))
    (test-assert ((condition-predicate 'type)
                  (handle-exceptions exn exn (psek-ref p 'x))))))

(test-group "an empty sequence has no first or last"
  (raises (psek-first empty-psek))
  (raises (psek-last empty-psek))
  (raises (psek-pop-front empty-psek))
  (raises (psek-pop-back empty-psek))
  (raises (esek-first (make-esek)))
  (raises (esek-last (make-esek)))
  (raises (esek-pop-front! (make-esek)))
  (raises (esek-pop-back! (make-esek)))
  (for-each
   (lambda (s)
     (raises/who sek-first (sek-first s))
     (raises/who sek-last (sek-last s)))
   (list empty-psek (make-esek))))

;; Each of these empties its argument before it builds the result, so it
;; has to check everything first.
(test-group "a destructive operation with a bad argument leaves its input alone"
  (for-each
   (lambda (op+name)
     (for-each
      (lambda (i)
        (let ((q (esek 'a 'b 'c)))
          (test (cdr op+name) (blamed-by (lambda () ((car op+name) q i))))
          (test '(a b c) (esek->list q))))
      (list 4 -1 'x 1.5 (expt 2 70))))
   (list (cons esek-split! 'esek-split!) (cons esek-carve! 'esek-carve!)
         (cons esek-take! 'esek-take!) (cons esek-drop! 'esek-drop!)))
  (for-each
   (lambda (op+name)
     (let ((q (esek 'a 'b 'c)))
       (test (cdr op+name) (blamed-by (lambda () ((car op+name) q 1 'sideways))))
       (test '(a b c) (esek->list q))))
   (list (cons esek-carve! 'esek-carve!) (cons esek-take! 'esek-take!)
         (cons esek-drop! 'esek-drop!)))
  (let ((q (esek 'a 'b))
        (r (esek 'c)))
    (raises/who esek-append! (esek-append! q r 'sideways))
    (test '(a b) (esek->list q))
    (test '(c) (esek->list r))
    (raises/who esek-append! (esek-append! q q))
    (raises/who esek-concat! (esek-concat! q q))
    (test '(a b) (esek->list q))))

(test-group "a callback is checked even when the sequence is empty"
  (for-each
   (lambda (s)
     (raises/who sek-for-each (sek-for-each s 'wrong))
     (raises/who sek-fold-left (sek-fold-left s 'wrong 0))
     (raises/who sek-fold-right (sek-fold-right s 'wrong 0))
     (raises/who sek-find (sek-find s 'wrong))
     (raises/who sek-map (sek-map s 'wrong))
     (raises/who sek-filter (sek-filter s 'wrong))
     (raises/who sek-sort (sek-sort s 'wrong))
     (raises/who sek-member? (sek-member? s 1 'wrong))
     (raises/who sek-map2 (sek-map2 s s 'wrong))
     (raises/who sek-equal? (sek-equal? s s 'wrong))
     (raises/who sek<? (sek<? s s 'wrong)))
   (list empty-psek (make-esek)))
  (raises/who psek-for-each (psek-for-each empty-psek 'wrong))
  (raises/who psek-map (psek-map empty-psek 'wrong))
  (raises/who esek-for-each (esek-for-each (make-esek) 'wrong))
  (raises/who esek-map! (esek-map! (make-esek) 'wrong))
  (raises/who esek-map! (esek-map! (psek 1 2) add1))
  (raises/who vector->psek (vector->psek '(1 2)))
  (raises/who list->psek (list->psek (vector 1 2)))
  (raises/who list->esek (list->esek 7))
  (raises/who build-psek (build-psek 0 'wrong))
  (raises/who generator->psek (generator->psek 'wrong)))

(test-group "a callback's results are checked where the operation uses them"
  (raises/who sek-append-map (sek-append-map (psek 1) (lambda (x) (list x))))
  (raises/who sek-unzip (sek-unzip (psek (cons 1 2) 3))))

(test-group "directions, sides, modes and counts are checked"
  (for-each
   (lambda (s)
     (raises/who sek-for-each (sek-for-each s void 'sideways))
     (raises/who sek-for-each/index (sek-for-each/index s void 'sideways))
     (raises/who sek-find (sek-find s odd? 'sideways))
     (raises/who sek->list (sek->list s 'sideways))
     (raises/who sek->generator (sek->generator s 'sideways))
     (raises/who sek-for-each2 (sek-for-each2 s s void 'sideways))
     (raises/who sek-copy (sek-copy s mode: 'deep)))
   (list (psek 1 2 3) (esek 1 2 3)))
  (raises/who esek-copy (esek-copy (esek 1) mode: 'deep))
  (raises/who sek-iter-move! (sek-iter-move! (sek-iterator (psek 1)) 'sideways))
  (for-each
   (lambda (n)
     (raises/who make-esek (make-esek n))
     (raises/who make-psek (make-psek n))
     (raises/who build-psek (build-psek n values))
     (raises/who build-esek (build-esek n values))
     (raises/who generator->psek (generator->psek (lambda () #!eof) n)))
   (list -1 3/2 1.0 'x))
  (raises/who sek-configure! (sek-configure! leaf-capacity: 1))
  (raises/who sek-configure! (sek-configure! short-threshold: 1000)))

(test-group "an invalidated iterator raises rather than reading stale storage"
  (let* ((q (list->esek '(1 2 3 4)))
         (it (sek-iterator q)))
    (esek-push-back! q 5)
    (raises/who sek-iter-get (sek-iter-get it))
    (raises/who sek-iter-move! (sek-iter-move! it))))

(test-group "a traversal raises if its callback updates the sequence"
  (let ((e (list->esek (range 300))))
    (raises/who sek-for-each (sek-for-each e (lambda (x) (esek-push-back! e x))))
    (raises/who esek-for-each (esek-for-each e (lambda (x) (esek-pop-front! e))))
    (raises/who sek-fold-left (sek-fold-left e (lambda (acc x) (esek-set! e 0 x)) 0))
    (raises/who sek-find (sek-find e (lambda (x) (esek-pop-back! e) #f)))
    (raises/who sek-map (sek-map e (lambda (x) (esek-push-front! e x))))
    (raises/who esek-map! (esek-map! e (lambda (x) (esek-push-back! e x) x)))
    (let ((g (sek->generator e)))
      (g)
      (esek-push-back! e 'x)
      (raises/who sek->generator (g)))))

;; sek-append* empties ephemeral arguments as it goes, so a bad element must
;; be found before the first of them is touched.
(test-group "sek-append* checks every element before consuming any"
  (let* ((inner (esek 1 2))
         (outer (esek inner 7)))
    (raises/who sek-append* (sek-append* outer))
    (test '(1 2) (esek->list inner))
    (test 2 (esek-length outer)))
  (let ((self (esek)))
    (esek-add! self self)
    (raises/who sek-append* (sek-append* self))
    (test 1 (esek-length self))))
