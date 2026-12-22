;;
;; The Sek tree -- Chargueraud & Pottier, ICFP 2026, sections 3.1 and 3.2.
;;
;; A sequence of items is either empty or a *level*: a front chunk, a
;; middle sequence, and a back chunk (Figure 9).  The middle sequence is
;; itself a Sek tree, one level deeper, whose items are chunks of the
;; current level's items.  Depth 0 items are the sequence's elements;
;; depth d+1 items are chunks of depth d items.
;;
;; Every level maintains three invariants:
;;   1. if the middle sequence is nonempty then front and back are nonempty;
;;   2. every chunk in a middle sequence is nonempty;
;;   3. two consecutive chunks of a middle sequence hold more than K items
;;      together (the density invariant, which bounds the depth).
;;
;; The empty tree is represented by #f.
;;

;; weight : the number of elements below this level
(define-fast-record sek:level
  (lvl weight front middle back)
  lvl?
  (weight lvl-weight)
  (front lvl-front)
  (middle lvl-middle)
  (back lvl-back))

(define-inline (pt-weight t) (if t (lvl-weight t) 0))

(define (make-level f m b)
  (lvl (fx+ (fx+ (chunk-weight f) (pt-weight m)) (chunk-weight b)) f m b))

;; --------------------------------------------------------------- push / pop

;; push-front (section 3.2).  x is an item of depth d whose weight is w.
(define (pt-push-front t x w d owner)
  (let ((k (capacity-at d)))
    (if (not t)
        (lvl w (chunk-singleton x w k owner) #f (make-chunk k owner))
        (let ((f (lvl-front t))
              (m (lvl-middle t))
              (b (lvl-back t))
              (w* (fx+ (lvl-weight t) w)))
          (cond
           ((not (chunk-full? f)) (lvl w* (chunk-push-front f x w owner) m b))
           ;; f is full; if b is empty then so is m (invariant 1), and f
           ;; can simply become the new back chunk
           ((chunk-empty? b) (lvl w* (chunk-singleton x w k owner) m f))
           (else
            (let ((m* (pt-push-front m f (chunk-weight f) (fx+ d 1) owner)))
              (lvl w* (chunk-singleton x w k owner) m* b))))))))

(define (pt-push-back t x w d owner)
  (let ((k (capacity-at d)))
    (if (not t)
        (lvl w (make-chunk k owner) #f (chunk-singleton x w k owner))
        (let ((f (lvl-front t))
              (m (lvl-middle t))
              (b (lvl-back t))
              (w* (fx+ (lvl-weight t) w)))
          (cond
           ((not (chunk-full? b)) (lvl w* f m (chunk-push-back b x w owner)))
           ((chunk-empty? f) (lvl w* b m (chunk-singleton x w k owner)))
           (else
            (let ((m* (pt-push-back m b (chunk-weight b) (fx+ d 1) owner)))
              (lvl w* f m* (chunk-singleton x w k owner)))))))))

;; pop-front (section 3.2): returns the item removed and the new tree.
(define (pt-pop-front t d owner)
  (let ((f (lvl-front t))
        (m (lvl-middle t))
        (b (lvl-back t))
        (mw (measure-at d)))
    (if (chunk-empty? f)
        ;; f empty implies m empty (invariant 1): the first item is in b
        (receive (x b*) (chunk-pop-front b mw owner)
          (values x (if (chunk-empty? b*)
                        #f
                        (lvl (fx- (lvl-weight t) (mw x)) f m b*))))
        (receive (x f*) (chunk-pop-front f mw owner)
          (let ((w* (fx- (lvl-weight t) (mw x))))
            (cond
             ((not (chunk-empty? f*)) (values x (lvl w* f* m b)))
             ;; the front chunk is now empty: refill it from the middle
             ;; sequence, which by invariant 2 yields a nonempty chunk
             (m (receive (c m*) (pt-pop-front m (fx+ d 1) owner)
                  (values x (lvl w* c m* b))))
             ((chunk-empty? b) (values x #f))
             (else (values x (lvl w* f* m b)))))))))

(define (pt-pop-back t d owner)
  (let ((f (lvl-front t))
        (m (lvl-middle t))
        (b (lvl-back t))
        (mw (measure-at d)))
    (if (chunk-empty? b)
        (receive (x f*) (chunk-pop-back f mw owner)
          (values x (if (chunk-empty? f*)
                        #f
                        (lvl (fx- (lvl-weight t) (mw x)) f* m b))))
        (receive (x b*) (chunk-pop-back b mw owner)
          (let ((w* (fx- (lvl-weight t) (mw x))))
            (cond
             ((not (chunk-empty? b*)) (values x (lvl w* f m b*)))
             (m (receive (c m*) (pt-pop-back m (fx+ d 1) owner)
                  (values x (lvl w* f m* c))))
             ((chunk-empty? f) (values x #f))
             (else (values x (lvl w* f m b*)))))))))

;; An ephemeral sequence may carry the shared zero-capacity stand-in on a
;; side it has never pushed to.  A level cannot, since pushing into its
;; front chunk must have somewhere to put the element, so a stand-in that
;; survives into a level is replaced here.
(define-inline (real-chunk c d owner)
  (if (fx= (chunk-capacity c) (capacity-at d)) c (make-chunk (capacity-at d) owner)))

;; populate-sides (section 3.2): restore invariant 1 by moving one chunk
;; out of the middle sequence onto each side that is empty.
(define (pt-populate-sides f m b d owner)
  (if (not m)
      (if (and (chunk-empty? f) (chunk-empty? b))
          #f
          (make-level (real-chunk f d owner) #f (real-chunk b d owner)))
      (receive (f* m*) (if (chunk-empty? f)
                           (pt-pop-front m (fx+ d 1) owner)
                           (values f m))
        (receive (b* m**) (if (and (chunk-empty? b) m*)
                              (pt-pop-back m* (fx+ d 1) owner)
                              (values b m*))
          (if (and (chunk-empty? f*) (chunk-empty? b*) (not m**))
              #f
              (make-level (real-chunk f* d owner) m** (real-chunk b* d owner)))))))

;; ---------------------------------------------------------------- get / set

(define (pt-ref t i d)
  (let* ((f (lvl-front t))
         (m (lvl-middle t))
         (wf (chunk-weight f))
         (wfm (fx+ wf (pt-weight m))))
    (cond
     ((fx< i wf) (chunk-ref-atomic f i d))
     ((fx< i wfm) (pt-ref m (fx- i wf) (fx+ d 1)))
     (else (chunk-ref-atomic (lvl-back t) (fx- i wfm) d)))))

;; If the chunk comes back unchanged, because the element was already
;; there, so does the level, and the spine above it is not rebuilt.
(define (pt-set t i x d owner)
  (let* ((f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (w (lvl-weight t))
         (wf (chunk-weight f))
         (wm (pt-weight m)))
    (cond
     ((fx< i wf)
      (let ((f* (chunk-set-atomic f i x d owner)))
        (if (eq? f f*) t (lvl w f* m b))))
     ((fx< i (fx+ wf wm))
      (let ((m* (pt-set m (fx- i wf) x (fx+ d 1) owner)))
        (if (eq? m m*) t (lvl w f m* b))))
     (else
      (let ((b* (chunk-set-atomic b (fx- (fx- i wf) wm) x d owner)))
        (if (eq? b b*) t (lvl w f m b*)))))))

;; Take ownership of the chunk that holds element i, and of the levels
;; above it, so that a caller may write into that chunk's vector
;; directly.  The shape of the tree does not change; only the sharing.
(define (pt-own t i d owner)
  (let* ((f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (w (lvl-weight t))
         (wf (chunk-weight f))
         (wm (pt-weight m)))
    (cond
     ((fx< i wf) (lvl w (chunk-own-atomic f i d owner) m b))
     ((fx< i (fx+ wf wm)) (lvl w f (pt-own m (fx- i wf) (fx+ d 1) owner) b))
     (else (lvl w f m (chunk-own-atomic b (fx- (fx- i wf) wm) d owner))))))

(define (pt-first-item t)
  (let ((f (lvl-front t)))
    (if (chunk-empty? f) (chunk-first (lvl-back t)) (chunk-first f))))

(define (pt-last-item t)
  (let ((b (lvl-back t)))
    (if (chunk-empty? b) (chunk-last (lvl-front t)) (chunk-last b))))

;; update-front and update-back (section 3.2): replace the first or last
;; item without any recursive call, so that merge can adjust the ends of
;; a middle sequence in time O(K).
(define (pt-update-front t e d owner)
  (let* ((mw (measure-at d))
         (f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (we (mw e)))
    (if (not (chunk-empty? f))
        (let ((old (chunk-first f)))
          (lvl (fx+ (lvl-weight t) (fx- we (mw old)))
               (chunk-set f 0 e (mw old) we owner) m b))
        (let ((old (chunk-first b)))
          (lvl (fx+ (lvl-weight t) (fx- we (mw old)))
               f m (chunk-set b 0 e (mw old) we owner))))))

(define (pt-update-back t e d owner)
  (let* ((mw (measure-at d))
         (f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (we (mw e)))
    (if (not (chunk-empty? b))
        (let ((old (chunk-last b)))
          (lvl (fx+ (lvl-weight t) (fx- we (mw old)))
               f m (chunk-set b (fx- (chunk-length b) 1) e (mw old) we owner)))
        (let ((old (chunk-last f)))
          (lvl (fx+ (lvl-weight t) (fx- we (mw old)))
               (chunk-set f (fx- (chunk-length f) 1) e (mw old) we owner) m b)))))

;; ---------------------------------------------------------------- splitting

;; Locate the split point inside chunk c, which holds items of depth d:
;; the item index q, the offset j of element i within that item, and the
;; weights of the items before q, of item q, and of the items after it.
(define (split-point c i d)
  (receive (q j) (chunk-item-at c i d)
    (let* ((w1 (fx- i j))
           (wq (if (fx= d 0) 1 (chunk-weight (chunk-ref c q))))
           (w2 (fx- (fx- (chunk-weight c) w1) wq)))
      (values q j w1 wq w2))))

;; The item at the split point, which a caller needs only below depth 0.
(define-inline (split-item c q d)
  (if (fx= d 0) #f (chunk-ref c q)))

;; The right-hand part of a split chunk.  The item at q belongs to the
;; right-hand sequence.  At the outermost level (keep? true) the view
;; simply starts at q, which puts the element where it belongs for
;; nothing; below it the item is handed back to the caller instead.
(define-inline (right-part keep? c q len w wq owner)
  (if keep?
      (chunk-sub c q (fx+ len 1) (fx+ w wq) owner)
      (chunk-sub c (fx+ q 1) len w owner)))

(define (solo-level c k owner)
  (if (chunk-empty? c) #f (make-level c #f (make-chunk k owner))))

;; 3-way split (section 3.2): returns the sequence before the item that
;; holds element i, that item, the index of i within it, and the sequence
;; after it.  When keep? is true the item is already in the fourth result.
(define (pt-split3 t i d owner keep?)
  (let* ((f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (wf (chunk-weight f))
         (wm (pt-weight m))
         (k (capacity-at d)))
    (cond
     ((fx< i wf)
      (receive (q j w1 wq w2) (split-point f i d)
        (values (solo-level (chunk-sub f 0 q w1 owner) k owner)
                (split-item f q d)
                j
                (pt-populate-sides
                 (right-part keep? f q (fx- (fx- (chunk-length f) q) 1) w2 wq owner)
                 m b d owner))))
     ((fx>= i (fx+ wf wm))
      (receive (q j w1 wq w2) (split-point b (fx- (fx- i wf) wm) d)
        (values (pt-populate-sides f m (chunk-sub b 0 q w1 owner) d owner)
                (split-item b q d)
                j
                (solo-level
                 (right-part keep? b q (fx- (fx- (chunk-length b) q) 1) w2 wq owner)
                 k owner))))
     (else
      (receive (m1 c j0 m2) (pt-split3 m (fx- i wf) (fx+ d 1) owner #f)
        (receive (q j w1 wq w2) (split-point c j0 d)
          (values (pt-populate-sides f m1 (chunk-sub c 0 q w1 owner) d owner)
                  (split-item c q d)
                  j
                  (pt-populate-sides
                   (right-part keep? c q (fx- (fx- (chunk-length c) q) 1) w2 wq owner)
                   m2 b d owner))))))))

;; Versions of pt-split3 that build only the side that is wanted.
(define (pt-take3 t i d owner)
  (let* ((f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (wf (chunk-weight f))
         (wm (pt-weight m))
         (k (capacity-at d)))
    (cond
     ((fx< i wf)
      (receive (q j w1 wq w2) (split-point f i d)
        (values (if (fx= q 0) #f (make-level (chunk-sub f 0 q w1 owner) #f (make-chunk k owner)))
                (split-item f q d)
                j)))
     ((fx>= i (fx+ wf wm))
      (receive (q j w1 wq w2) (split-point b (fx- (fx- i wf) wm) d)
        (values (pt-populate-sides f m (chunk-sub b 0 q w1 owner) d owner)
                (split-item b q d)
                j)))
     (else
      (receive (m1 c j0) (pt-take3 m (fx- i wf) (fx+ d 1) owner)
        (receive (q j w1 wq w2) (split-point c j0 d)
          (values (pt-populate-sides f m1 (chunk-sub c 0 q w1 owner) d owner)
                  (split-item c q d)
                  j)))))))

(define (pt-drop3 t i d owner keep?)
  (let* ((f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (wf (chunk-weight f))
         (wm (pt-weight m))
         (k (capacity-at d)))
    (cond
     ((fx< i wf)
      (receive (q j w1 wq w2) (split-point f i d)
        (values (split-item f q d)
                j
                (pt-populate-sides
                 (right-part keep? f q (fx- (fx- (chunk-length f) q) 1) w2 wq owner)
                 m b d owner))))
     ((fx>= i (fx+ wf wm))
      (receive (q j w1 wq w2) (split-point b (fx- (fx- i wf) wm) d)
        (values (split-item b q d)
                j
                (solo-level
                 (right-part keep? b q (fx- (fx- (chunk-length b) q) 1) w2 wq owner)
                 k owner))))
     (else
      (receive (c j0 m2) (pt-drop3 m (fx- i wf) (fx+ d 1) owner #f)
        (receive (q j w1 wq w2) (split-point c j0 d)
          (values (split-item c q d)
                  j
                  (pt-populate-sides
                   (right-part keep? c q (fx- (fx- (chunk-length c) q) 1) w2 wq owner)
                   m2 b d owner))))))))

;; 2-way split at the top level, where every item weighs one.
(define (pt-split t i owner)
  (cond
   ((fx= i 0) (values #f t))
   ((fx= i (pt-weight t)) (values t #f))
   (else
    (receive (t1 e j t2) (pt-split3 t i 0 owner #t)
      (values t1 t2)))))

(define (pt-take t i owner)
  (cond
   ((fx= i 0) #f)
   ((fx= i (pt-weight t)) t)
   (else (receive (t1 e j) (pt-take3 t i 0 owner) t1))))

(define (pt-drop t i owner)
  (cond
   ((fx= i 0) t)
   ((fx= i (pt-weight t)) #f)
   (else (receive (e j t2) (pt-drop3 t i 0 owner #t) t2))))

;; ------------------------------------------------------------ concatenation

;; Fuse adjacent chunks, left to right, whenever two of them fit in one
;; chunk, skipping empty ones.  Afterwards any two adjacent results hold
;; more than k items together, which is the density invariant.
(define (fuse-chunks cs k owner)
  (let skip ((cs cs))
    (cond
     ((null? cs) '())
     ((chunk-empty? (car cs)) (skip (cdr cs)))
     (else
      (let scan ((acc (car cs)) (cs (cdr cs)))
        (cond
         ((null? cs) (list acc))
         ((chunk-empty? (car cs)) (scan acc (cdr cs)))
         ((fx<= (fx+ (chunk-length acc) (chunk-length (car cs))) k)
          (scan (chunk-fuse acc (car cs) owner) (cdr cs)))
         (else (cons acc (scan (car cs) (cdr cs))))))))))

;; Everything but the last element, and the last element of a nonempty
;; list.
(define (split-last xs)
  (match xs
    ((x) (values '() x))
    ((x . rest) (receive (front lst) (split-last rest)
                  (values (cons x front) lst)))))

(define (snoc xs x) (append xs (list x)))

(define (group-into-chunks xs k owner)
  (let loop ((xs xs) (acc '()))
    (if (null? xs)
        (reverse acc)
        (let ((n (fxmin k (length xs))))
          (loop (list-tail xs n)
                (cons (chunk-of-list (take xs n) k weight-measure owner) acc))))))

;; concat (section 3.2)
(define (pt-concat t1 t2 d owner)
  (cond
   ((not t1) t2)
   ((not t2) t1)
   (else
    ;; If the front chunk of the left level is empty then so is its
    ;; middle, and its back chunk can take its place: a swap, so that no
    ;; fresh empty chunk is allocated.
    (receive (f1 b1) (if (chunk-empty? (lvl-front t1))
                         (values (lvl-back t1) (lvl-front t1))
                         (values (lvl-front t1) (lvl-back t1)))
      (receive (f2 b2) (if (chunk-empty? (lvl-back t2))
                           (values (lvl-back t2) (lvl-front t2))
                           (values (lvl-front t2) (lvl-back t2)))
        (make-level f1
                    (pt-merge (lvl-middle t1) (list b1 f2) (lvl-middle t2) (fx+ d 1) owner)
                    b2))))))

(define (push-all-back t cs d owner)
  (fold (lambda (c t) (pt-push-back t c (chunk-weight c) d owner)) t cs))

;; merge (section 3.2): build a middle sequence representing m1 ; L ; m2
;; that obeys the density invariant.  m1 and m2 are trees at depth d, so
;; their items are chunks of depth d-1 items.
(define (pt-merge m1 L m2 d owner)
  (let ((kf (capacity-at (fx- d 1))))
    (cond
     ;; both middles empty: the fused list is the whole sequence
     ((and (not m1) (not m2))
      (push-all-back #f (fuse-chunks L kf owner) d owner))
     ;; only m2 survives: fuse L with its first chunk and re-attach
     ((not m1)
      (receive (front lst) (split-last (fuse-chunks (snoc L (pt-first-item m2)) kf owner))
        (fold (lambda (c t) (pt-push-front t c (chunk-weight c) d owner))
              (pt-update-front m2 lst d owner)
              (reverse front))))
     ((not m2)
      (let ((rs (fuse-chunks (cons (pt-last-item m1) L) kf owner)))
        (push-all-back (pt-update-back m1 (car rs) d owner) (cdr rs) d owner)))
     (else
      (let ((rs (fuse-chunks (cons (pt-last-item m1) (snoc L (pt-first-item m2))) kf owner)))
        (match rs
          ((r)
           ;; everything fused into one chunk: keep it at the end of m1
           ;; and drop the first chunk of m2
           (let ((m1* (pt-update-back m1 r d owner)))
             (receive (_ m2*) (pt-pop-front m2 d owner)
               (if m2* (merge-levels m1* '() m2* d owner) m1*))))
          ((r . rest)
           (receive (mid lst) (split-last rest)
             (merge-levels (pt-update-back m1 r d owner)
                           mid
                           (pt-update-front m2 lst d owner)
                           d owner)))))))))

;; The non-terminal case of merge: peel one level off each side, stow the
;; leftover chunks of L in the adjoining chunks, and recurse one level
;; down.
(define (merge-levels m1 L m2 d owner)
  (let ((k (capacity-at d)))
    (receive (F1 B1) (if (chunk-empty? (lvl-front m1))
                         (values (lvl-back m1) (lvl-front m1))
                         (values (lvl-front m1) (lvl-back m1)))
      (receive (F2 B2) (if (chunk-empty? (lvl-back m2))
                           (values (lvl-back m2) (lvl-front m2))
                           (values (lvl-front m2) (lvl-back m2)))
        ;; fill B1 from the left and F2 from the right, then box up the rest
        (receive (B1* rest)
            (let loop ((c B1) (xs L))
              (if (or (null? xs) (chunk-full? c))
                  (values c xs)
                  (loop (chunk-push-back c (car xs) (chunk-weight (car xs)) owner) (cdr xs))))
          (receive (F2* rest*)
              (let loop ((c F2) (xs (reverse rest)))
                (if (or (null? xs) (chunk-full? c))
                    (values c (reverse xs))
                    (loop (chunk-push-front c (car xs) (chunk-weight (car xs)) owner) (cdr xs))))
            (let* ((tail (if (chunk-empty? F2*) '() (list F2*)))
                   (tail (if (null? rest*)
                             tail
                             (append (group-into-chunks rest* k owner) tail)))
                   (L* (if (chunk-empty? B1*) tail (cons B1* tail))))
              (make-level F1
                          (pt-merge (lvl-middle m1) L* (lvl-middle m2) (fx+ d 1) owner)
                          B2))))))))

;; ---------------------------------------------------------------- traversal

;; c holds items of depth d; visit its elements in order.
(define (chunk-for-each c d proc)
  (let ((n (chunk-length c)))
    (if (fx= d 0)
        (do ((i 0 (fx+ i 1))) ((fx>= i n))
          (proc (chunk-ref c i)))
        (do ((i 0 (fx+ i 1))) ((fx>= i n))
          (chunk-for-each (chunk-ref c i) (fx- d 1) proc)))))

(define (pt-for-each t d proc)
  (when t
    (chunk-for-each (lvl-front t) d proc)
    (pt-for-each (lvl-middle t) (fx+ d 1) proc)
    (chunk-for-each (lvl-back t) d proc)))

;; Visit the items (not the elements) of a tree, in order.
(define (pt-items-for-each t d proc)
  (when t
    (let ((items (lambda (c)
                   (let ((n (chunk-length c)))
                     (do ((i 0 (fx+ i 1))) ((fx>= i n))
                       (proc (chunk-ref c i)))))))
      (items (lvl-front t))
      (pt-items-for-each (lvl-middle t) (fx+ d 1)
                         (lambda (c)
                           (let ((n (chunk-length c)))
                             (do ((i 0 (fx+ i 1))) ((fx>= i n))
                               (proc (chunk-ref c i))))))
      (items (lvl-back t)))))
