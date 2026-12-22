;;
;; SRFI-18 threads and persistent sequences.
;;
;; A persistent push may fill a slot of a shared support in place, when
;; no chunk's view covers it.  Several threads that extend one persistent
;; sequence at once all try to claim the same slot; exactly one claim may
;; succeed, and the others must copy.  Here many threads repeatedly push
;; onto one shared sequence -- each extending a version of its own, and
;; the shared base -- and every version they built is checked afterwards:
;; a lost claim race would show up as one thread's element in another's
;; sequence.  Readers of one ephemeral sequence run alongside.
;;

(define (pusher base base-list tag rounds)
  (lambda ()
    (let loop ((k 0) (acc '()))
      (if (= k rounds)
          acc
          (let* ((s (if (even? k) (psek-push-back base (list tag k)) (psek-push-front base (list tag k))))
                 (s2 (psek-push-back s (list tag k 'b))))
            (thread-yield!)
            (loop (+ k 1) (cons (list k s s2) acc)))))))

(define (check-pushed base-list tag results)
  (every (lambda (r)
           (let* ((k (car r))
                  (s (cadr r))
                  (s2 (caddr r))
                  (xs (if (even? k)
                          (append base-list (list (list tag k)))
                          (cons (list tag k) base-list))))
             (sek-validate-psek s)
             (sek-validate-psek s2)
             (and (equal? (psek->list s) xs)
                  (equal? (psek->list s2) (append xs (list (list tag k 'b)))))))
         results))

(test-group "threads sharing persistent sequences"
  (for-each
   (lambda (cfg)
     (configure! cfg)
     (test-assert (cfg-name cfg)
       (let* ((base-list (range 50))
              ;; built by pushing, so that its supports have free slots
              (base (fold (lambda (x s) (psek-push-back s x)) empty-psek base-list))
              (threads (map (lambda (tag)
                              (make-thread (pusher base base-list tag 400)))
                            (range 8))))
         (for-each thread-start! threads)
         (let ((results (map thread-join! threads)))
           (and (every (lambda (tag r) (check-pushed base-list tag r)) (range 8) results)
                (equal? (psek->list base) base-list))))))
   '((2 2 0) (4 4 4) (128 16 32)))
  (configure-default!)

  ;; several threads may read one ephemeral sequence at once
  (let* ((e (list->esek (range 5000)))
         (readers (map (lambda (i)
                         (make-thread
                          (lambda ()
                            (let loop ((k 0) (ok #t))
                              (if (= k 20)
                                  ok
                                  (let ((xs (sek->list e))
                                        (s (sek-fold-left e + 0)))
                                    (thread-yield!)
                                    (loop (+ k 1)
                                          (and ok (equal? xs (range 5000)) (= s 12497500)))))))))
                       (range 4))))
    (for-each thread-start! readers)
    (test '(#t #t #t #t) (map thread-join! readers))))
