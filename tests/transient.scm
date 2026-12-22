;;
;; Differential random testing of the transient interface: a pool holding
;; a mixture of ephemeral and persistent sequences, many of which share
;; internal structure because they descend from one another by snapshot
;; and edit.  Every sequence in the pool is checked against a list after
;; every single step, which is where a mistake in the ownership discipline
;; shows up: an in-place update to a chunk that some snapshot still
;; observes corrupts that snapshot, and nothing else notices.
;;
;; Requires from the driver: `random-int`, `stream->list` (the elements
;; as read by a generator), `take`, `drop`, `last`.
;;

;; kind is 'p or 'e; seq is a psek or an esek; lst is the reference
(define-record-type pool-entry (entry kind seq lst) entry?
  (kind entry-kind) (seq entry-seq) (lst entry-list))

(define (entry->list en)
  (if (eq? (entry-kind en) 'p) (psek->list (entry-seq en)) (esek->list (entry-seq en))))

(define (entry-len en)
  (if (eq? (entry-kind en) 'p) (psek-length (entry-seq en)) (esek-length (entry-seq en))))

(define (fail where what got expected)
  (error 'transient-tests (string-append where ": " what) got expected))

(define (check-entry en where)
  (if (eq? (entry-kind en) 'p)
      (sek-validate-psek (entry-seq en))
      (sek-validate-esek (entry-seq en)))
  (unless (equal? (entry->list en) (entry-list en))
    (fail where "contents" (entry->list en) (entry-list en)))
  (let ((ys (stream->list (entry-seq en))))
    (unless (equal? ys (entry-list en))
      (fail where "streamed contents" ys (entry-list en))))
  (unless (= (entry-len en) (length (entry-list en)))
    (fail where "length" (entry-len en) (length (entry-list en))))
  en)

(define (check-pool pool where)
  (vector-for-each (lambda (en) (check-entry en where)) pool))

(define transient-counter 0)
(define (transient-next!)
  (set! transient-counter (+ transient-counter 1))
  transient-counter)

(define transient-max-length 300)

(define (transient-step! pool)
  (let* ((n (vector-length pool))
         (i (random-int n))
         (en (vector-ref pool i))
         (s (entry-seq en))
         (xs (entry-list en))
         (len (length xs))
         (ephemeral? (eq? (entry-kind en) 'e))
         (op (random-int 18))
         (en*
          (case op
            ((0 1)
             (let ((x (transient-next!)))
               (if ephemeral?
                   (begin (esek-push-front! s x) (entry 'e s (cons x xs)))
                   (entry 'p (psek-push-front s x) (cons x xs)))))
            ((2 3 4)
             (let ((x (transient-next!)))
               (if ephemeral?
                   (begin (esek-push-back! s x) (entry 'e s (append xs (list x))))
                   (entry 'p (psek-push-back s x) (append xs (list x))))))
            ((5 6)
             (cond
              ((zero? len) en)
              (ephemeral?
               (let ((x (esek-pop-front! s)))
                 (unless (equal? x (car xs)) (fail "esek-pop-front!" "element" x (car xs)))
                 (entry 'e s (cdr xs))))
              (else
               (receive (x s*) (psek-pop-front s)
                 (unless (equal? x (car xs)) (fail "psek-pop-front" "element" x (car xs)))
                 (entry 'p s* (cdr xs))))))
            ((7 8)
             (cond
              ((zero? len) en)
              (ephemeral?
               (let ((x (esek-pop-back! s)))
                 (unless (equal? x (last xs)) (fail "esek-pop-back!" "element" x (last xs)))
                 (entry 'e s (take xs (- len 1)))))
              (else
               (receive (x s*) (psek-pop-back s)
                 (unless (equal? x (last xs)) (fail "psek-pop-back" "element" x (last xs)))
                 (entry 'p s* (take xs (- len 1)))))))
            ((9)
             (if (zero? len)
                 en
                 (let* ((j (random-int len))
                        (x (transient-next!))
                        (got (if ephemeral? (esek-ref s j) (psek-ref s j))))
                   (unless (equal? got (list-ref xs j)) (fail "ref" "element" got (list-ref xs j)))
                   (let ((ys (append (take xs j) (list x) (drop xs (+ j 1)))))
                     (if ephemeral?
                         (begin (esek-set! s j x) (entry 'e s ys))
                         (entry 'p (psek-set s j x) ys))))))
            ;; snapshot and edit: park the converted version in another
            ;; slot, so that the original and the conversion stay live
            ;; together and keep sharing structure
            ((10 11)
             (let ((j (random-int n)))
               (unless (= j i)
                 (vector-set! pool j (if ephemeral?
                                         (entry 'p (esek-snapshot s) xs)
                                         (entry 'e (psek-edit s) xs))))
               en))
            ((12)
             (if ephemeral?
                 (entry 'e (esek-copy s mode: (if (zero? (random-int 2)) 'share 'copy)) xs)
                 en))
            ((13 14)
             (let* ((j (random-int n))
                    (other (vector-ref pool j)))
               (cond
                ((> (+ len (length (entry-list other))) transient-max-length) en)
                ((and ephemeral? (= i j)) en)
                (ephemeral?
                 (esek-append! s (entry-seq other))
                 ;; appending an ephemeral sequence empties it
                 (when (eq? (entry-kind other) 'e)
                   (vector-set! pool j (entry 'e (entry-seq other) '())))
                 (entry 'e s (append xs (entry-list other))))
                (else
                 (let ((o (if (eq? (entry-kind other) 'e)
                              (esek-snapshot (entry-seq other))
                              (entry-seq other))))
                   (entry 'p (psek-append s o) (append xs (entry-list other))))))))
            ((15)
             (let ((j (random-int (+ len 1))))
               (if ephemeral?
                   (receive (e1 e2) (esek-split! s j)
                     (check-entry (entry 'e e1 (take xs j)) "esek-split! left")
                     (check-entry (entry 'e e2 (drop xs j)) "esek-split! right")
                     (if (zero? (random-int 2))
                         (entry 'e e1 (take xs j))
                         (entry 'e e2 (drop xs j))))
                   (receive (s1 s2) (psek-split s j)
                     (check-entry (entry 'p s1 (take xs j)) "psek-split left")
                     (check-entry (entry 'p s2 (drop xs j)) "psek-split right")
                     (if (zero? (random-int 2))
                         (entry 'p s1 (take xs j))
                         (entry 'p s2 (drop xs j)))))))
            ((16)
             (let ((j (random-int (+ len 1))))
               (if ephemeral?
                   (if (zero? (random-int 2))
                       (begin (esek-take! s j) (entry 'e s (take xs j)))
                       (begin (esek-drop! s j) (entry 'e s (drop xs j))))
                   (if (zero? (random-int 2))
                       (entry 'p (psek-take s j) (take xs j))
                       (entry 'p (psek-drop s j) (drop xs j))))))
            ((17)
             (if (and ephemeral? (> len 0))
                 (let* ((j (random-int (+ len 1)))
                        (side (if (zero? (random-int 2)) 'front 'back))
                        (other (esek-carve! s j side)))
                   (if (eq? side 'back)
                       (begin
                         (check-entry (entry 'e other (drop xs j)) "esek-carve! returned")
                         (entry 'e s (take xs j)))
                       (begin
                         (check-entry (entry 'e other (take xs j)) "esek-carve! returned")
                         (entry 'e s (drop xs j)))))
                 en))
            (else en))))
    ;; an ephemeral operation mutates in place, so the slot it came from
    ;; now describes the mutated sequence
    (vector-set! pool i en*)
    ;; only persistent versions may be duplicated across slots
    (when (and (eq? (entry-kind en*) 'p) (zero? (random-int 5)))
      (vector-set! pool (random-int n) en*))
    (check-pool pool (string-append "op " (number->string op)))))

(define (run-transient-random-tests steps slots)
  (let ((pool (make-vector slots #f)))
    (do ((i 0 (+ i 1))) ((= i slots))
      (vector-set! pool i (if (even? i) (entry 'e (make-esek) '()) (entry 'p empty-psek '()))))
    (do ((k 0 (+ k 1))) ((= k steps))
      (transient-step! pool))
    #t))

(test-group "transient sequences, randomized"
  (for-each
   (lambda (cfg)
     (configure! cfg)
     (test-assert (cfg-name cfg)
       (every (lambda (seed)
                (random-seed! seed)
                (run-transient-random-tests 600 5))
              '(1 2 3))))
   configurations)
  (configure-default!))

(test-group "transient sequences, by hand"
  ;; a snapshot is not disturbed by later updates to its source
  (let* ((e (list->esek (range 500)))
         (snap (esek-snapshot e)))
    (do ((i 0 (+ i 1))) ((= i 200)) (esek-pop-front! e))
    (do ((i 0 (+ i 1))) ((= i 200)) (esek-push-back! e (- i)))
    (test (range 500) (psek->list snap))
    (test (append (map (lambda (i) (+ i 200)) (range 300)) (map - (range 200)))
          (esek->list e)))
  ;; ... and neither does an edit of a persistent sequence disturb the original
  (let* ((p (list->psek (range 500)))
         (e2 (psek-edit p)))
    (do ((i 0 (+ i 1))) ((= i 100)) (esek-set! e2 i 'x))
    (test (range 500) (psek->list p))
    (test 'x (esek-ref e2 50))))
