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

(define-inline (make-level f m b)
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

;; pop-front (section 3.2), returning only the new tree: the tree without
;; its first item, an item of depth d.  The item itself is
;; (pt-first-item t), which the caller reads first, since an owned chunk
;; shrinks in place.
(define (pt-drop-front t d owner)
  (let ((f (lvl-front t))
        (m (lvl-middle t))
        (b (lvl-back t)))
    (if (chunk-empty? f)
        ;; f empty implies m empty (invariant 1): the first item is in b
        (let* ((w (item-weight (chunk-first b) d))
               (b* (chunk-drop-front b w owner)))
          (if (chunk-empty? b*)
              #f
              (lvl (fx- (lvl-weight t) w) f m b*)))
        (let* ((w (item-weight (chunk-first f) d))
               (f* (chunk-drop-front f w owner))
               (w* (fx- (lvl-weight t) w)))
          (cond
           ((not (chunk-empty? f*)) (lvl w* f* m b))
           ;; the front chunk is now empty: refill it from the middle
           ;; sequence, which by invariant 2 yields a nonempty chunk
           (m (let* ((c (pt-first-item m))
                     (m* (pt-drop-front m (fx+ d 1) owner)))
                (lvl w* c m* b)))
           ((chunk-empty? b) #f)
           (else (lvl w* f* m b)))))))

;; pop-back, likewise: the tree without (pt-last-item t).
(define (pt-drop-back t d owner)
  (let ((f (lvl-front t))
        (m (lvl-middle t))
        (b (lvl-back t)))
    (if (chunk-empty? b)
        (let* ((w (item-weight (chunk-last f) d))
               (f* (chunk-drop-back f w owner)))
          (if (chunk-empty? f*)
              #f
              (lvl (fx- (lvl-weight t) w) f* m b)))
        (let* ((w (item-weight (chunk-last b) d))
               (b* (chunk-drop-back b w owner))
               (w* (fx- (lvl-weight t) w)))
          (cond
           ((not (chunk-empty? b*)) (lvl w* f m b*))
           (m (let* ((c (pt-last-item m))
                     (m* (pt-drop-back m (fx+ d 1) owner)))
                (lvl w* f m* c)))
           ((chunk-empty? f) #f)
           (else (lvl w* f m b*)))))))

;; populate-sides (section 3.2): restore invariant 1 by moving one chunk
;; out of the middle sequence onto each side that is empty.  Each step
;; reads the chunk it moves before dropping it from the middle, since an
;; owned chunk shrinks in place; and each case ends in a tail call, which
;; CHICKEN compiles without an intermediate continuation.
(define (pt-populate-sides f m b d owner)
  (cond
   ((not m) (populate-done f #f b d owner))
   ((chunk-empty? f)
    (let ((c (pt-first-item m)))
      (populate-back c (pt-drop-front m (fx+ d 1) owner) b d owner)))
   (else (populate-back f m b d owner))))

(define (populate-back f m b d owner)
  (cond
   ((and m (chunk-empty? b))
    (let ((c (pt-last-item m)))
      (populate-done f (pt-drop-back m (fx+ d 1) owner) c d owner)))
   (else (populate-done f m b d owner))))

(define (populate-done f m b d owner)
  (cond
   (m (level-of-sides f m b d owner))
   ;; the sizes are never negative, so this asks whether either is nonzero
   ((fx> (fxior (chunk-size f) (chunk-size b)) 0) (level-of-sides f m b d owner))
   (else #f)))

;; A level of f, m and b.  An ephemeral sequence may carry the shared
;; zero-capacity stand-in on a side it has never pushed to.  A level
;; cannot, since pushing into its front chunk must have somewhere to put
;; the element, so a stand-in that survives into a level is replaced
;; here by a real chunk.
(define (level-of-sides f m b d owner)
  (let ((k (capacity-at d)))
    (if (fx= (chunk-capacity f) k)
        (if (fx= (chunk-capacity b) k)
            (make-level f m b)
            (make-level f m (make-chunk k owner)))
        (if (fx= (chunk-capacity b) k)
            (make-level (make-chunk k owner) m b)
            (make-level (make-chunk k owner) m (make-chunk k owner))))))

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
  (let* ((f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (we (item-weight e d)))
    (if (not (chunk-empty? f))
        (let ((wo (item-weight (chunk-first f) d)))
          (lvl (fx+ (lvl-weight t) (fx- we wo))
               (chunk-set f 0 e wo we owner) m b))
        (let ((wo (item-weight (chunk-first b) d)))
          (lvl (fx+ (lvl-weight t) (fx- we wo))
               f m (chunk-set b 0 e wo we owner))))))

(define (pt-update-back t e d owner)
  (let* ((f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (we (item-weight e d)))
    (if (not (chunk-empty? b))
        (let ((wo (item-weight (chunk-last b) d)))
          (lvl (fx+ (lvl-weight t) (fx- we wo))
               f m (chunk-set b (fx- (chunk-length b) 1) e wo we owner)))
        (let ((wo (item-weight (chunk-last f) d)))
          (lvl (fx+ (lvl-weight t) (fx- we wo))
               (chunk-set f (fx- (chunk-length f) 1) e wo we owner) m b)))))

;; ---------------------------------------------------------------- splitting

;; The result of a 3-way split: the sequence before the item that holds
;; the split point, that item, the index of the split point within it,
;; and the sequence after it.  The one-sided splits leave the side they
;; do not build #f.  A record, rather than four values: see
;; chunk-drop-back.
(define-fast-record sek:cut
  (make-cut left item index right)
  cut?
  (left cut-left)
  (item cut-item)
  (index cut-index)
  (right cut-right))

;; Locate the split point inside chunk c, which holds items of depth d,
;; and bind in body: the item index q, the offset j of element i within
;; that item, and the weights of the items before q, of item q, and of
;; the items after it.
(define-syntax let-split-point
  (syntax-rules ()
    ((_ (q j w1 wq w2) (c i d) body ...)
     (let ((%c c) (%i i) (%d d))
       (let-item-at (q j) (%c %i %d)
         (let* ((w1 (fx- %i j))
                (wq (if (fx= %d 0) 1 (chunk-weight (chunk-ref %c q))))
                (w2 (fx- (fx- (chunk-weight %c) w1) wq)))
           body ...))))))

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

;; 3-way split (section 3.2): the cut at the item that holds element i.
;; When keep? is true the item is already in the right-hand sequence.
(define (pt-split3 t i d owner keep?)
  (let* ((f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (wf (chunk-weight f))
         (wm (pt-weight m))
         (k (capacity-at d)))
    (cond
     ((fx< i wf)
      (let-split-point (q j w1 wq w2) (f i d)
        (let* ((left (solo-level (chunk-sub f 0 q w1 owner) k owner))
               (right (pt-populate-sides
                       (right-part keep? f q (fx- (fx- (chunk-length f) q) 1) w2 wq owner)
                       m b d owner)))
          (make-cut left (split-item f q d) j right))))
     ((fx>= i (fx+ wf wm))
      (let-split-point (q j w1 wq w2) (b (fx- (fx- i wf) wm) d)
        (let* ((left (pt-populate-sides f m (chunk-sub b 0 q w1 owner) d owner))
               (right (solo-level
                       (right-part keep? b q (fx- (fx- (chunk-length b) q) 1) w2 wq owner)
                       k owner)))
          (make-cut left (split-item b q d) j right))))
     (else
      (let* ((r (pt-split3 m (fx- i wf) (fx+ d 1) owner #f))
             (c (cut-item r)))
        (let-split-point (q j w1 wq w2) (c (cut-index r) d)
          (let* ((left (pt-populate-sides f (cut-left r) (chunk-sub c 0 q w1 owner) d owner))
                 (right (pt-populate-sides
                         (right-part keep? c q (fx- (fx- (chunk-length c) q) 1) w2 wq owner)
                         (cut-right r) b d owner)))
            (make-cut left (split-item c q d) j right))))))))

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
      (let-split-point (q j w1 wq w2) (f i d)
        (make-cut (if (fx= q 0) #f (make-level (chunk-sub f 0 q w1 owner) #f (make-chunk k owner)))
                  (split-item f q d)
                  j
                  #f)))
     ((fx>= i (fx+ wf wm))
      (let-split-point (q j w1 wq w2) (b (fx- (fx- i wf) wm) d)
        (make-cut (pt-populate-sides f m (chunk-sub b 0 q w1 owner) d owner)
                  (split-item b q d)
                  j
                  #f)))
     (else
      (let* ((r (pt-take3 m (fx- i wf) (fx+ d 1) owner))
             (c (cut-item r)))
        (let-split-point (q j w1 wq w2) (c (cut-index r) d)
          (make-cut (pt-populate-sides f (cut-left r) (chunk-sub c 0 q w1 owner) d owner)
                    (split-item c q d)
                    j
                    #f)))))))

(define (pt-drop3 t i d owner keep?)
  (let* ((f (lvl-front t))
         (m (lvl-middle t))
         (b (lvl-back t))
         (wf (chunk-weight f))
         (wm (pt-weight m))
         (k (capacity-at d)))
    (cond
     ((fx< i wf)
      (let-split-point (q j w1 wq w2) (f i d)
        (make-cut #f
                  (split-item f q d)
                  j
                  (pt-populate-sides
                   (right-part keep? f q (fx- (fx- (chunk-length f) q) 1) w2 wq owner)
                   m b d owner))))
     ((fx>= i (fx+ wf wm))
      (let-split-point (q j w1 wq w2) (b (fx- (fx- i wf) wm) d)
        (make-cut #f
                  (split-item b q d)
                  j
                  (solo-level
                   (right-part keep? b q (fx- (fx- (chunk-length b) q) 1) w2 wq owner)
                   k owner))))
     (else
      (let* ((r (pt-drop3 m (fx- i wf) (fx+ d 1) owner #f))
             (c (cut-item r)))
        (let-split-point (q j w1 wq w2) (c (cut-index r) d)
          (make-cut #f
                    (split-item c q d)
                    j
                    (pt-populate-sides
                     (right-part keep? c q (fx- (fx- (chunk-length c) q) 1) w2 wq owner)
                     (cut-right r) b d owner))))))))

;; 2-way split at the top level, where every item weighs one: a cut whose
;; left and right parts are the first i elements and the rest.
(define (pt-split t i owner)
  (cond
   ((fx= i 0) (make-cut #f #f 0 t))
   ((fx= i (pt-weight t)) (make-cut t #f 0 #f))
   (else (pt-split3 t i 0 owner #t))))

(define (pt-take t i owner)
  (cond
   ((fx= i 0) #f)
   ((fx= i (pt-weight t)) t)
   (else (cut-left (pt-take3 t i 0 owner)))))

(define (pt-drop t i owner)
  (cond
   ((fx= i 0) t)
   ((fx= i (pt-weight t)) #f)
   (else (cut-right (pt-drop3 t i 0 owner #t)))))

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

;; The last element of a nonempty list, and the list without it.
(define (last-of xs)
  (if (null? (cdr xs)) (car xs) (last-of (cdr xs))))

(define (but-last xs)
  (if (null? (cdr xs)) '() (cons (car xs) (but-last (cdr xs)))))

(define (snoc xs x) (append xs (list x)))

;; The items xs, which are chunks, boxed into chunks of at most k items.
(define (group-into-chunks xs k owner)
  (let loop ((xs xs) (acc '()))
    (if (null? xs)
        (reverse acc)
        (let ((data (make-vector k none)))
          (let fill ((xs xs) (n 0) (w 0))
            (if (or (null? xs) (fx= n k))
                (loop xs (cons (mk-chunk (make-support data 0 n) 0 n w owner) acc))
                (let ((c (car xs)))
                  (vector-set! data n c)
                  (fill (cdr xs) (fx+ n 1) (fx+ w (chunk-weight c))))))))))

;; concat (section 3.2)
(define (pt-concat t1 t2 d owner)
  (cond
   ((not t1) t2)
   ((not t2) t1)
   (else
    ;; If the front chunk of the left level is empty then so is its
    ;; middle, and its back chunk can take its place: a swap, so that no
    ;; fresh empty chunk is allocated.  Likewise on the right.
    (let* ((swap1? (chunk-empty? (lvl-front t1)))
           (f1 (if swap1? (lvl-back t1) (lvl-front t1)))
           (b1 (if swap1? (lvl-front t1) (lvl-back t1)))
           (swap2? (chunk-empty? (lvl-back t2)))
           (f2 (if swap2? (lvl-back t2) (lvl-front t2)))
           (b2 (if swap2? (lvl-front t2) (lvl-back t2))))
      (make-level f1
                  (pt-merge (lvl-middle t1) (list b1 f2) (lvl-middle t2) (fx+ d 1) owner)
                  b2)))))

;; Push the chunks cs onto the back of t, in order, or onto its front, so
;; that they come before it in order.
(define (push-all-back t cs d owner)
  (if (null? cs)
      t
      (push-all-back (pt-push-back t (car cs) (chunk-weight (car cs)) d owner) (cdr cs) d owner)))

(define (push-all-front t cs d owner)
  (let loop ((t t) (cs (reverse cs)))
    (if (null? cs)
        t
        (loop (pt-push-front t (car cs) (chunk-weight (car cs)) d owner) (cdr cs)))))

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
      (let ((rs (fuse-chunks (snoc L (pt-first-item m2)) kf owner)))
        (push-all-front (pt-update-front m2 (last-of rs) d owner) (but-last rs) d owner)))
     ((not m2)
      (let ((rs (fuse-chunks (cons (pt-last-item m1) L) kf owner)))
        (push-all-back (pt-update-back m1 (car rs) d owner) (cdr rs) d owner)))
     (else
      (let ((rs (fuse-chunks (cons (pt-last-item m1) (snoc L (pt-first-item m2))) kf owner)))
        (match rs
          ((r)
           ;; everything fused into one chunk: keep it at the end of m1
           ;; and drop the first chunk of m2
           (let* ((m1* (pt-update-back m1 r d owner))
                  (m2* (pt-drop-front m2 d owner)))
             (if m2* (merge-levels m1* '() m2* d owner) m1*)))
          ((r . rest)
           (merge-levels (pt-update-back m1 r d owner)
                         (but-last rest)
                         (pt-update-front m2 (last-of rest) d owner)
                         d owner))))))))

;; Push the first n chunks of xs onto the back of chunk c, or the chunks
;; xs onto its front so that they come before its items in order.
(define (push-items-back c xs n owner)
  (if (fx= n 0)
      c
      (push-items-back (chunk-push-back c (car xs) (chunk-weight (car xs)) owner)
                       (cdr xs) (fx- n 1) owner)))

(define (push-items-front c xs owner)
  (let loop ((c c) (xs (reverse xs)))
    (if (null? xs)
        c
        (loop (chunk-push-front c (car xs) (chunk-weight (car xs)) owner) (cdr xs)))))

;; The non-terminal case of merge: peel one level off each side, stow the
;; leftover chunks of L in the adjoining chunks, and recurse one level
;; down.
(define (merge-levels m1 L m2 d owner)
  (let* ((k (capacity-at d))
         (swap1? (chunk-empty? (lvl-front m1)))
         (F1 (if swap1? (lvl-back m1) (lvl-front m1)))
         (B1 (if swap1? (lvl-front m1) (lvl-back m1)))
         (swap2? (chunk-empty? (lvl-back m2)))
         (F2 (if swap2? (lvl-back m2) (lvl-front m2)))
         (B2 (if swap2? (lvl-front m2) (lvl-back m2)))
         ;; fill B1 from the left and F2 from the right, then box up the rest
         (n1 (fxmin (length L) (fx- (chunk-capacity B1) (chunk-size B1))))
         (B1* (push-items-back B1 L n1 owner))
         (rest (list-tail L n1))
         (nr (length rest))
         (n2 (fxmin nr (fx- (chunk-capacity F2) (chunk-size F2))))
         (F2* (push-items-front F2 (list-tail rest (fx- nr n2)) owner))
         (rest* (take rest (fx- nr n2)))
         (tail (if (chunk-empty? F2*) '() (list F2*)))
         (tail (if (null? rest*)
                   tail
                   (append (group-into-chunks rest* k owner) tail)))
         (L* (if (chunk-empty? B1*) tail (cons B1* tail))))
    (make-level F1
                (pt-merge (lvl-middle m1) L* (lvl-middle m2) (fx+ d 1) owner)
                B2)))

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
