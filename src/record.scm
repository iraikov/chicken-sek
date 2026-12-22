;;
;; Records for the library's internal structures, as tagged vectors.
;;
;; The chunks, supports, tree levels and the other internal structures are
;; read on every push, pop and access.  CHICKEN's `define-record-type`
;; defines each accessor as a closure over the record type, which the
;; compiler does not inline, so a field read through it is a procedure
;; call.  `define-fast-record` defines instead a vector whose slot 0 holds
;; a private tag, and accessors that are plain `vector-ref` and
;; `vector-set!`, which the compiler inlines within this compilation unit.
;; The public types (persistent and ephemeral sequences, iterators) use
;; `define-record-type`, so that they are disjoint from every other type
;; and print as themselves.
;;
;; The tag is a fresh pair made when the library is loaded, and the
;; vectors never reach user code, so the predicate cannot mistake a user's
;; vector, or an element stored in a sequence, for one of these records.
;;
;;   (define-fast-record tag (constructor field ...) predicate
;;     (field accessor [modifier]) ...)
;;
;; The constructor takes every field, in the order the fields are listed;
;; tag names the record type in its tag.
;;

(define-syntax define-fast-record
  (syntax-rules ()
    ((_ tag (constructor arg ...) predicate (field accessor . modifier) ...)
     (begin
       (define tag-object (list 'tag))
       (define (constructor field ...) (vector tag-object field ...))
       (define (predicate obj)
         (and (vector? obj)
              (fx> (vector-length obj) 0)
              (eq? (vector-ref obj 0) tag-object)))
       (fast-record-fields 1 (field accessor . modifier) ...)))))

;; The accessor and the optional modifier of each field, the first field
;; being in slot i.
(define-syntax fast-record-fields
  (syntax-rules ()
    ((_ i) (begin))
    ((_ i (field accessor) more ...)
     (begin
       (define (accessor obj) (vector-ref obj i))
       (fast-record-fields (+ i 1) more ...)))
    ((_ i (field accessor modifier) more ...)
     (begin
       (define (accessor obj) (vector-ref obj i))
       (define (modifier obj value) (vector-set! obj i value))
       (fast-record-fields (+ i 1) more ...)))))
