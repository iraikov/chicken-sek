;;
;; Records whose accessors can be inlined by the compiler.
;;
;; CHICKEN's `define-record-type` defines each accessor as a closure
;; over the record type, which the compiler does not inline, so every
;; field read is a procedure call, and the library reads fields on
;; every push, pop and access.  `define-fast-record` defines the same
;; procedures as plain lambdas over a quoted tag, which the compiler
;; inlines within this compilation unit.
;;
;; As in racket-sek's `struct/unchecked`, the accessors and modifiers do
;; not check that their argument is a record of the type: every entry
;; point of the library checks its arguments before an accessor sees them,
;; and a field only ever holds a value of its declared kind.  The
;; predicate and the constructor are exact.
;;
;;   (define-fast-record tag (constructor field ...) predicate
;;     (field accessor [modifier]) ...)
;;
;; The constructor must take every field, in the order the fields are
;; listed.  tag is the symbol the record carries, which is also the name
;; `set-record-printer!` knows it by.
;;

(define-syntax define-fast-record
  (er-macro-transformer
   (lambda (form rename compare)
     (let* ((tag (cadr form))
            (ctor (caddr form))
            (pred (cadddr form))
            (fields (cddddr form))
            (%begin (rename 'begin))
            (%define (rename 'define))
            (%quote (rename 'quote)))
       (unless (equal? (cdr ctor) (map car fields))
         (error (quote define-fast-record) "constructor must take every field, in order" ctor))
       `(,%begin
         (,%define (,(car ctor) ,@(cdr ctor))
                   (##sys#make-structure (,%quote ,tag) ,@(cdr ctor)))
         (,%define (,pred obj) (##sys#structure? obj (,%quote ,tag)))
         ,@(let loop ((fs fields) (i 1) (acc '()))
             (if (null? fs)
                 (reverse acc)
                 (let* ((f (car fs))
                        (get (cadr f))
                        (set (and (pair? (cddr f)) (caddr f)))
                        (acc (cons `(,%define (,get obj) (##sys#slot obj ,i)) acc))
                        (acc (if set
                                 (cons `(,%define (,set obj val) (##sys#setslot obj ,i val)) acc)
                                 acc)))
                   (loop (cdr fs) (+ i 1) acc)))))))))
