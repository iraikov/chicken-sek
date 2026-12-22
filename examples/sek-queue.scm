;;
;; Queues built on Sek sequences.
;;
;; Two queues, each a thin layer over one flavor of sequence:
;;
;;   squeue  a mutable first-in, first-out queue, an ephemeral sequence
;;           (esek).  Its first eleven procedures have the interface of the
;;           `queues` egg, with `squeue` in place of `queue`; the rest are
;;           what a sequence adds: indexing, removal from the back, joining
;;           two queues, and snapshots.
;;
;;   fqueue  a persistent queue, a persistent sequence (psek).  Every
;;           operation returns a new queue and leaves the old one as it was,
;;           as a functional queue in Standard ML or OCaml does.
;;
;; `squeue-snapshot` and `fqueue-edit` convert between the two cheaply, so a
;; program can fill a queue in place and hand out immutable copies of it.
;; The procedures are aliases for sequence operations, so an error names
;; the sequence operation rather than the queue one.
;;
;; Include this file in a program that imports `sek`.
;;

;; ------------------------------------------------- squeue: a mutable queue

(define (make-squeue) (make-esek))
(define (squeue? x) (esek? x))
(define (squeue-length q) (esek-length q))
(define (squeue-empty? q) (esek-empty? q))
(define (squeue-first q) (esek-first q))
(define (squeue-last q) (esek-last q))

;; Add x at the back, and remove and return the element at the front.
(define (squeue-add! q x) (esek-push-back! q x))
(define (squeue-remove! q) (esek-pop-front! q))

(define (squeue->list q) (esek->list q))
(define (list->squeue xs) (list->esek xs))

;; Put x, or the elements of xs in order, back at the front, so that they
;; are the next ones removed.
(define (squeue-push-back! q x) (esek-push-front! q x))
(define (squeue-push-back-list! q xs)
  (for-each (lambda (x) (esek-push-front! q x)) (reverse xs)))

;; What a sequence adds.

;; The element at position i, counted from the front: O(log n).
(define (squeue-ref q i) (esek-ref q i))

;; Remove and return the element at the back, which makes the queue a
;; double-ended one.
(define (squeue-remove-last! q) (esek-pop-back! q))

;; Move every element of other to the back of q, in order, leaving other
;; empty: O(log n), where the queues egg moves the elements one by one.
(define (squeue-append! q other) (esek-append! q other))

;; Remove the first k elements of q and return them as a new queue:
;; O(log n).
(define (squeue-take-front! q k) (esek-carve! q k 'front))

;; An immutable copy of the queue's current contents, as an fqueue.  It
;; takes constant time when nothing has changed since the last snapshot, and
;; O(log n) otherwise; later changes to q do not affect it.
(define (squeue-snapshot q) (esek-snapshot q))

;; ---------------------------------------------- fqueue: a persistent queue

(define fqueue-empty empty-psek)
(define (fqueue? x) (psek? x))
(define (fqueue-length q) (psek-length q))
(define (fqueue-empty? q) (psek-empty? q))
(define (fqueue-first q) (psek-first q))
(define (fqueue-last q) (psek-last q))
(define (fqueue-ref q i) (psek-ref q i))

;; The queue with x added at the back.
(define (fqueue-add q x) (psek-push-back q x))

;; Two values: the element at the front, and the queue without it.
(define (fqueue-remove q) (psek-pop-front q))

;; The queue of the elements of q followed by those of r.
(define (fqueue-append q r) (psek-append q r))

(define (fqueue->list q) (psek->list q))
(define (list->fqueue xs) (list->psek xs))

;; A mutable queue that starts with the contents of q, which it shares
;; until either is changed.
(define (fqueue-edit q) (psek-edit q))
