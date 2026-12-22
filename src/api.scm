;;
;; The public procedures, as thin wrappers over those of sek-core.
;;
;; sek-core is compiled without CHICKEN's checks, which include the check
;; that a procedure was given the number of arguments it takes.  These
;; wrappers are compiled with them, so a call with the wrong number of
;; arguments raises an error here instead of reaching sek-core.  Each one
;; passes on exactly the arguments it was given, so the defaults of the
;; optional and keyword arguments are those of sek-core.  The other checks
;; (that the arguments have the right types and lie in range) are made by
;; sek-core itself, and name the operation the caller called.
;;
;; A procedure added to the interface needs a wrapper here as well as a
;; line in the export list of sek.scm.
;;

(define (psek? x) (%psek? x))
(define (psek . xs) (apply %psek xs))
(define (psek-empty? s) (%psek-empty? s))
(define (psek-length s) (%psek-length s))
(define (psek-cons s x) (%psek-cons s x))
(define (psek-add s x) (%psek-add s x))
(define (psek-push-front s x) (%psek-push-front s x))
(define (psek-push-back s x) (%psek-push-back s x))
(define (psek-pop-front s) (%psek-pop-front s))
(define (psek-pop-back s) (%psek-pop-back s))
(define (psek-first s) (%psek-first s))
(define (psek-last s) (%psek-last s))
(define (psek-ref s i) (%psek-ref s i))
(define (psek-set s i x) (%psek-set s i x))
(define (psek-append s1 s2) (%psek-append s1 s2))
(define (psek-split s i) (%psek-split s i))
(define (psek-take s i) (%psek-take s i))
(define (psek-drop s i) (%psek-drop s i))
(define (psek->list s) (%psek->list s))
(define (list->psek xs) (%list->psek xs))
(define (psek->vector s) (%psek->vector s))
(define (vector->psek v) (%vector->psek v))
(define (psek-for-each s proc) (%psek-for-each s proc))
(define (psek-map s proc) (%psek-map s proc))
(define (esek? x) (%esek? x))
(define (esek . xs) (apply %esek xs))
(define make-esek
  (case-lambda
   (() (%make-esek))
   ((n) (%make-esek n))
   ((n v) (%make-esek n v))
   (args (error 'make-esek "bad argument count" (length args)))))
(define (esek-empty? e) (%esek-empty? e))
(define (esek-length e) (%esek-length e))
(define (esek-cons! e x) (%esek-cons! e x))
(define (esek-add! e x) (%esek-add! e x))
(define (esek-push-front! e x) (%esek-push-front! e x))
(define (esek-push-back! e x) (%esek-push-back! e x))
(define (esek-pop-front! e) (%esek-pop-front! e))
(define (esek-pop-back! e) (%esek-pop-back! e))
(define (esek-first e) (%esek-first e))
(define (esek-last e) (%esek-last e))
(define (esek-ref e i) (%esek-ref e i))
(define (esek-set! e i x) (%esek-set! e i x))
(define esek-append!
  (case-lambda
   ((e other) (%esek-append! e other))
   ((e other side) (%esek-append! e other side))
   (args (error 'esek-append! "bad argument count" (length args)))))
(define (esek-concat! e1 e2) (%esek-concat! e1 e2))
(define (esek-split! e i) (%esek-split! e i))
(define esek-carve!
  (case-lambda
   ((e i) (%esek-carve! e i))
   ((e i side) (%esek-carve! e i side))
   (args (error 'esek-carve! "bad argument count" (length args)))))
(define esek-take!
  (case-lambda
   ((e i) (%esek-take! e i))
   ((e i side) (%esek-take! e i side))
   (args (error 'esek-take! "bad argument count" (length args)))))
(define esek-drop!
  (case-lambda
   ((e i) (%esek-drop! e i))
   ((e i side) (%esek-drop! e i side))
   (args (error 'esek-drop! "bad argument count" (length args)))))
(define (esek-clear! e) (%esek-clear! e))
(define (esek-assign! e1 e2) (%esek-assign! e1 e2))
(define (esek->list e) (%esek->list e))
(define (list->esek xs) (%list->esek xs))
(define (esek->vector e) (%esek->vector e))
(define (esek-for-each e proc) (%esek-for-each e proc))
(define (esek-snapshot e) (%esek-snapshot e))
(define (esek-snapshot-and-clear! e) (%esek-snapshot-and-clear! e))
(define (psek-edit s) (%psek-edit s))
(define (esek-copy e . options) (apply %esek-copy e options))
(define sek-iterator
  (case-lambda
   ((s) (%sek-iterator s))
   ((s i) (%sek-iterator s i))
   (args (error 'sek-iterator "bad argument count" (length args)))))
(define (sek-iter? x) (%sek-iter? x))
(define (sek-iter-index it) (%sek-iter-index it))
(define (sek-iter-finished? it) (%sek-iter-finished? it))
(define (sek-iter-get it) (%sek-iter-get it))
(define sek-iter-move!
  (case-lambda
   ((it) (%sek-iter-move! it))
   ((it dir) (%sek-iter-move! it dir))
   (args (error 'sek-iter-move! "bad argument count" (length args)))))
(define (sek-iter-reach! it i) (%sek-iter-reach! it i))
(define (sek-iter-set! it x) (%sek-iter-set! it x))
(define (sek? v) (%sek? v))
(define (sek-length s) (%sek-length s))
(define (sek-empty? s) (%sek-empty? s))
(define (sek-ref s i) (%sek-ref s i))
(define (sek-first s) (%sek-first s))
(define (sek-last s) (%sek-last s))
(define sek->generator
  (case-lambda
   ((s) (%sek->generator s))
   ((s dir) (%sek->generator s dir))
   (args (error 'sek->generator "bad argument count" (length args)))))
(define sek-for-each
  (case-lambda
   ((s proc) (%sek-for-each s proc))
   ((s proc dir) (%sek-for-each s proc dir))
   (args (error 'sek-for-each "bad argument count" (length args)))))
(define sek-for-each/index
  (case-lambda
   ((s proc) (%sek-for-each/index s proc))
   ((s proc dir) (%sek-for-each/index s proc dir))
   (args (error 'sek-for-each/index "bad argument count" (length args)))))
(define (sek-fold-left s proc init) (%sek-fold-left s proc init))
(define (sek-fold-right s proc init) (%sek-fold-right s proc init))
(define sek-find
  (case-lambda
   ((s pred) (%sek-find s pred))
   ((s pred dir) (%sek-find s pred dir))
   (args (error 'sek-find "bad argument count" (length args)))))
(define sek-find-index
  (case-lambda
   ((s pred) (%sek-find-index s pred))
   ((s pred dir) (%sek-find-index s pred dir))
   (args (error 'sek-find-index "bad argument count" (length args)))))
(define sek-find-map
  (case-lambda
   ((s proc) (%sek-find-map s proc))
   ((s proc dir) (%sek-find-map s proc dir))
   (args (error 'sek-find-map "bad argument count" (length args)))))
(define (sek-for-all? s pred) (%sek-for-all? s pred))
(define (sek-exists? s pred) (%sek-exists? s pred))
(define sek-member?
  (case-lambda
   ((s v) (%sek-member? s v))
   ((s v same?) (%sek-member? s v same?))
   (args (error 'sek-member? "bad argument count" (length args)))))
(define (sek-memq? s v) (%sek-memq? s v))
(define sek->list
  (case-lambda
   ((s) (%sek->list s))
   ((s dir) (%sek->list s dir))
   (args (error 'sek->list "bad argument count" (length args)))))
(define (sek->vector s) (%sek->vector s))
(define sek-equal?
  (case-lambda
   ((s1 s2) (%sek-equal? s1 s2))
   ((s1 s2 same?) (%sek-equal? s1 s2 same?))
   (args (error 'sek-equal? "bad argument count" (length args)))))
(define (sek<? s1 s2 less-than?) (%sek<? s1 s2 less-than?))
(define sek-hash
  (case-lambda
   ((s) (%sek-hash s))
   ((s hash-element) (%sek-hash s hash-element))
   (args (error 'sek-hash "bad argument count" (length args)))))
(define sek-for-each2
  (case-lambda
   ((s1 s2 proc) (%sek-for-each2 s1 s2 proc))
   ((s1 s2 proc dir) (%sek-for-each2 s1 s2 proc dir))
   (args (error 'sek-for-each2 "bad argument count" (length args)))))
(define (sek-fold-left2 s1 s2 proc init) (%sek-fold-left2 s1 s2 proc init))
(define (sek-fold-right2 s1 s2 proc init) (%sek-fold-right2 s1 s2 proc init))
(define (sek-for-all2? s1 s2 pred) (%sek-for-all2? s1 s2 pred))
(define (sek-exists2? s1 s2 pred) (%sek-exists2? s1 s2 pred))
(define (sek-map s proc) (%sek-map s proc))
(define (sek-map/index s proc) (%sek-map/index s proc))
(define (sek-map2 s1 s2 proc) (%sek-map2 s1 s2 proc))
(define (sek-filter s pred) (%sek-filter s pred))
(define (sek-filter-map s proc) (%sek-filter-map s proc))
(define (sek-partition s pred) (%sek-partition s pred))
(define (sek-reverse s) (%sek-reverse s))
(define (sek-zip s1 s2) (%sek-zip s1 s2))
(define (sek-unzip s) (%sek-unzip s))
(define (sek-append* s) (%sek-append* s))
(define (sek-append-map s proc) (%sek-append-map s proc))
(define (sek-sort s less?) (%sek-sort s less?))
(define sek-uniq
  (case-lambda
   ((s) (%sek-uniq s))
   ((s same?) (%sek-uniq s same?))
   (args (error 'sek-uniq "bad argument count" (length args)))))
(define (sek-merge s1 s2 less?) (%sek-merge s1 s2 less?))
(define (sek-sub s start size) (%sek-sub s start size))
(define (sek-take s n) (%sek-take s n))
(define (sek-drop s n) (%sek-drop s n))
(define (sek-take-right s n) (%sek-take-right s n))
(define (sek-drop-right s n) (%sek-drop-right s n))
(define (sek-insert s i v) (%sek-insert s i v))
(define (sek-delete s i) (%sek-delete s i))
(define sek-index-of
  (case-lambda
   ((s v) (%sek-index-of s v))
   ((s v same?) (%sek-index-of s v same?))
   (args (error 'sek-index-of "bad argument count" (length args)))))
(define (sek-copy s . options) (apply %sek-copy s options))
(define esek-fill!
  (case-lambda
   ((e x) (%esek-fill! e x))
   ((e x start) (%esek-fill! e x start))
   ((e x start end) (%esek-fill! e x start end))
   (args (error 'esek-fill! "bad argument count" (length args)))))
(define esek-copy!
  (case-lambda
   ((dst dst-start src) (%esek-copy! dst dst-start src))
   ((dst dst-start src src-start) (%esek-copy! dst dst-start src src-start))
   ((dst dst-start src src-start src-end) (%esek-copy! dst dst-start src src-start src-end))
   (args (error 'esek-copy! "bad argument count" (length args)))))
(define (esek-map! e proc) (%esek-map! e proc))
(define (esek-map/index! e proc) (%esek-map/index! e proc))
(define make-psek
  (case-lambda
   ((n) (%make-psek n))
   ((n v) (%make-psek n v))
   (args (error 'make-psek "bad argument count" (length args)))))
(define (build-psek n proc) (%build-psek n proc))
(define (build-esek n proc) (%build-esek n proc))
(define generator->psek
  (case-lambda
   ((g) (%generator->psek g))
   ((g n) (%generator->psek g n))
   (args (error 'generator->psek "bad argument count" (length args)))))
(define generator->esek
  (case-lambda
   ((g) (%generator->esek g))
   ((g n) (%generator->esek g n))
   (args (error 'generator->esek "bad argument count" (length args)))))
(define (sek-configure! . options) (apply %sek-configure! options))
(define (sek-validate-psek s) (%sek-validate-psek s))
(define (sek-validate-esek e) (%sek-validate-esek e))
(define (sek-iter-check it) (%sek-iter-check it))
(define (sek-check-block-copy) (%sek-check-block-copy))
