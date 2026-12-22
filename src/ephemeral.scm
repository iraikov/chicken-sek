;;
;; Ephemeral sequences -- Chargueraud & Pottier, ICFP 2026, section 3.6.
;;
;; An ephemeral sequence is the unboxed root level of a Sek tree, plus an
;; ownership id and two extra chunks: the *inner front* and *inner back*,
;; each of which is either empty or full.  The inner chunks sit between
;; the outer chunks and the middle sequence, and defeat the scenario in
;; which alternating pushes and pops cascade to the bottom of the tree
;; every time: with them, a cascade is paid for by at least K operations,
;; which makes push and pop amortized O(log_K N).
;;
;; The sequence denoted is   front ++ ifront ++ middle ++ iback ++ back.
;;
;; Every chunk whose id equals the sequence's id is uniquely owned by it
;; and may be updated in place.  Taking a snapshot installs a fresh id,
;; at which point every chunk in the structure silently becomes
;; immutable.
;;

(define-record-type esek-type
  (%make-esek id front ifront middle iback back version folded)
  esek?
  (id esek-id set-esek-id!)
  (front esek-front set-esek-front!)
  (ifront esek-ifront set-esek-ifront!)
  (middle esek-middle set-esek-middle!)
  (iback esek-iback set-esek-iback!)
  (back esek-back set-esek-back!)
  ;; the magnitude counts updates; a negative sign says that `folded`
  ;; holds a middle sequence left by a snapshot for the next update
  (version esek-version set-esek-version!)
  (folded esek-folded set-esek-folded!))

(define-inline (check-esek who v)
  (unless (esek? v) (sek-type-error who "esek" v)))

;; The front and back chunks start as the shared zero-capacity stand-in;
;; a real chunk is allocated by the first push to that side.
(define (new-esek id)
  (%make-esek id empty-chunk empty-chunk #f empty-chunk empty-chunk 1 #f))

;; An ephemeral sequence of n elements, element i being (proc i), built a
;; chunk at a time, with every chunk owned by the new sequence.
(define (esek-build n proc)
  (let ((id (fresh-id!)))
    (if (= n 0)
        (new-esek id)
        (let ((t (build-tree n proc id)))
          (%make-esek id (lvl-front t) empty-chunk (lvl-middle t) empty-chunk
                      (lvl-back t) 1 #f)))))

(define (make-esek #!optional (n 0) (v #f))
  (unless (natural? n) (sek-type-error 'make-esek "exact nonnegative integer" n))
  (esek-build n (lambda (_) v)))

(define (esek . xs) (list->esek xs))

;; -------------------------------------------------------- iterator validity

;; Every update advances the version; an iterator records the version at
;; its birth and is valid exactly while the sequence still carries it.
;; Creating an iterator therefore only reads the sequence.  The sign of
;; the field says whether a snapshot has left a fold for the next update
;; to adopt (see `esek-snapshot`); every update runs this before it looks
;; at the structure, so this is where the fold is adopted.
(define-inline (esek-invalidate-iterators! e)
  (let ((v (esek-version e)))
    (if (fx< v 0)
        (adopt-fold! e v)
        (set-esek-version! e (fx+ v 1)))))

;; An update has exclusive access, so it may install the fold -- several
;; fields at once.  Nothing has changed since the fold was made, because
;; any update would have adopted it first.
(define (adopt-fold! e v)
  (set-esek-middle! e (esek-folded e))
  (set-esek-ifront! e empty-chunk)
  (set-esek-iback! e empty-chunk)
  (set-esek-folded! e #f)
  (set-esek-version! e (fx+ (fxneg v) 1)))

;; Invalidate every iterator, and return a birth date for the one
;; iterator that is allowed to survive.
(define (esek-invalidate-iterators-except! e)
  (esek-invalidate-iterators! e)
  (esek-version e))

(define-inline (esek-iterator-born! e) (fxabs (esek-version e)))

(define (esek-iterator-valid? e birth)
  (or (not (check-iterator-validity?))
      (fx= birth (fxabs (esek-version e)))))

(define-inline (esek-unchanged? e birth)
  (fx= birth (fxabs (esek-version e))))

;; A traversal that hands elements to the caller's code checks, before
;; each element, that the sequence has not been updated since it began.
(define (raise-updated who)
  (sek-argument-error who "sequence was updated during the traversal"))

;; The middle sequence with both inner chunks pushed onto it.  With e's
;; own id as owner the pushes may update e's chunks in place; with
;; no-owner they leave e untouched.
(define (middle-with-inner e owner)
  (let* ((ibk (esek-iback e))
         (ifr (esek-ifront e))
         (m (esek-middle e))
         (m (if (chunk-empty? ibk) m (pt-push-back m ibk (chunk-weight ibk) 1 owner))))
    (if (chunk-empty? ifr) m (pt-push-front m ifr (chunk-weight ifr) 1 owner))))

;; Push both inner chunks into the middle sequence.
(define (esek-flush-inner! e)
  (esek-invalidate-iterators! e)
  (set-esek-middle! e (middle-with-inner e (esek-id e)))
  (set-esek-iback! e empty-chunk)
  (set-esek-ifront! e empty-chunk))

(define-inline (%esek-length e)
  (fx+ (fx+ (chunk-weight (esek-front e)) (chunk-weight (esek-ifront e)))
       (fx+ (pt-weight (esek-middle e))
            (fx+ (chunk-weight (esek-iback e)) (chunk-weight (esek-back e))))))

(define (esek-length e)
  (check-esek 'esek-length e)
  (%esek-length e))

(define (esek-empty? e)
  (check-esek 'esek-empty? e)
  (fx= 0 (%esek-length e)))

(define (%esek-clear! e)
  (esek-invalidate-iterators! e)
  (set-esek-id! e (fresh-id!))
  (set-esek-front! e empty-chunk)
  (set-esek-ifront! e empty-chunk)
  (set-esek-middle! e #f)
  (set-esek-iback! e empty-chunk)
  (set-esek-back! e empty-chunk))

(define (esek-clear! e)
  (check-esek 'esek-clear! e)
  (%esek-clear! e))

;; --------------------------------------------------------------------- push

(define (esek-cons! e x)
  (check-esek 'esek-cons! e)
  (esek-invalidate-iterators! e)
  (let ((id (esek-id e))
        (f (esek-front e)))
    (if (not (chunk-full? f))
        ;; an in-place push returns the very same chunk
        (let ((f* (chunk-push-front f x 1 id)))
          (unless (eq? f f*) (set-esek-front! e f*)))
        ;; the front chunk is full: demote it to the inner front, first
        ;; pushing the (necessarily full) old inner front into the middle
        (let ((ifr (esek-ifront e)))
          (unless (chunk-empty? ifr)
            (set-esek-middle! e (pt-push-front (esek-middle e) ifr (chunk-weight ifr) 1 id)))
          (set-esek-ifront! e f)
          (set-esek-front! e (chunk-singleton x 1 (capacity-at 0) id))))))

(define (esek-add! e x)
  (check-esek 'esek-add! e)
  (esek-invalidate-iterators! e)
  (let ((id (esek-id e))
        (b (esek-back e)))
    (if (not (chunk-full? b))
        (let ((b* (chunk-push-back b x 1 id)))
          (unless (eq? b b*) (set-esek-back! e b*)))
        (let ((ibk (esek-iback e)))
          (unless (chunk-empty? ibk)
            (set-esek-middle! e (pt-push-back (esek-middle e) ibk (chunk-weight ibk) 1 id)))
          (set-esek-iback! e b)
          (set-esek-back! e (chunk-singleton x 1 (capacity-at 0) id))))))

(define esek-push-front! esek-cons!)
(define esek-push-back! esek-add!)

;; ---------------------------------------------------------------------- pop

(define (esek-pop-front! e)
  (check-esek 'esek-pop-front! e)
  (let loop ()
    (esek-invalidate-iterators! e)
    (let ((id (esek-id e))
          (f (esek-front e)))
      (cond
       ;; the common case, which returns one value rather than two
       ((and (not (chunk-empty? f)) (chunk-owned? f id))
        (owned-pop-front! f 1))
       ((not (chunk-empty? f))
        (let ((x (chunk-first f)))
          (set-esek-front! e (chunk-drop-front f 1 id))
          x))
       ;; refill the front chunk from whatever comes next
       ((not (chunk-empty? (esek-ifront e)))
        (set-esek-front! e (esek-ifront e))
        (set-esek-ifront! e empty-chunk)
        (loop))
       ((esek-middle e)
        => (lambda (t)
             (let ((c (pt-first-item t)))
               ;; a chunk from a middle sequence is never empty
               ;; (invariant 2) unless the structure is broken
               (when (chunk-empty? c) (inconsistent-structure))
               (set-esek-middle! e (pt-drop-front t 1 id))
               (set-esek-front! e c)
               (loop))))
       ((not (chunk-empty? (esek-iback e)))
        (set-esek-front! e (esek-iback e))
        (set-esek-iback! e empty-chunk)
        (loop))
       ((not (chunk-empty? (esek-back e)))
        (let* ((b (esek-back e))
               (x (chunk-first b)))
          (set-esek-back! e (chunk-drop-front b 1 id))
          x))
       (else (sek-argument-error 'esek-pop-front! "sequence is empty"))))))

(define (esek-pop-back! e)
  (check-esek 'esek-pop-back! e)
  (let loop ()
    (esek-invalidate-iterators! e)
    (let ((id (esek-id e))
          (b (esek-back e)))
      (cond
       ((and (not (chunk-empty? b)) (chunk-owned? b id))
        (owned-pop-back! b 1))
       ((not (chunk-empty? b))
        (let ((x (chunk-last b)))
          (set-esek-back! e (chunk-drop-back b 1 id))
          x))
       ((not (chunk-empty? (esek-iback e)))
        (set-esek-back! e (esek-iback e))
        (set-esek-iback! e empty-chunk)
        (loop))
       ((esek-middle e)
        => (lambda (t)
             (let ((c (pt-last-item t)))
               (when (chunk-empty? c) (inconsistent-structure))
               (set-esek-middle! e (pt-drop-back t 1 id))
               (set-esek-back! e c)
               (loop))))
       ((not (chunk-empty? (esek-ifront e)))
        (set-esek-back! e (esek-ifront e))
        (set-esek-ifront! e empty-chunk)
        (loop))
       ((not (chunk-empty? (esek-front e)))
        (let* ((f (esek-front e))
               (x (chunk-last f)))
          (set-esek-front! e (chunk-drop-back f 1 id))
          x))
       (else (sek-argument-error 'esek-pop-back! "sequence is empty"))))))

;; ------------------------------------------------------------------ get/set

;; Locate element i among the five components of the sequence; i must
;; already be known to be in range.
(define (esek-locate e i)
  (let* ((nf (chunk-weight (esek-front e)))
         (ni (chunk-weight (esek-ifront e)))
         (nm (pt-weight (esek-middle e)))
         (nj (chunk-weight (esek-iback e)))
         (a1 (fx+ nf ni))
         (a2 (fx+ a1 nm))
         (a3 (fx+ a2 nj)))
    (cond
     ((fx< i nf) (values 'front i))
     ((fx< i a1) (values 'ifront (fx- i nf)))
     ((fx< i a2) (values 'middle (fx- i a1)))
     ((fx< i a3) (values 'iback (fx- i a2)))
     (else (values 'back (fx- i a3))))))

(define (located-middle e)
  (or (esek-middle e) (inconsistent-structure)))

;; The same walk as `esek-locate`, written out so that the read, which is
;; the common operation, returns one value rather than two.
(define (esek-ref/who who e i)
  (check-esek who e)
  (check-index who (%esek-length e) i)
  (let* ((f (esek-front e))
         (nf (chunk-weight f)))
    (if (fx< i nf)
        (chunk-ref f i)
        (let* ((fi (esek-ifront e))
               (a1 (fx+ nf (chunk-weight fi))))
          (if (fx< i a1)
              (chunk-ref fi (fx- i nf))
              (let* ((m (esek-middle e))
                     (a2 (fx+ a1 (pt-weight m))))
                (if (fx< i a2)
                    (pt-ref (located-middle e) (fx- i a1) 1)
                    (let* ((bi (esek-iback e))
                           (a3 (fx+ a2 (chunk-weight bi))))
                      (if (fx< i a3)
                          (chunk-ref bi (fx- i a2))
                          (chunk-ref (esek-back e) (fx- i a3)))))))))))

(define (esek-ref e i) (esek-ref/who 'esek-ref e i))

(define (esek-set! e i x)
  (check-esek 'esek-set! e)
  (check-index 'esek-set! (%esek-length e) i)
  ;; a set may replace a shared chunk with a private copy, so any
  ;; iterator holding on to the old chunk has to go
  (esek-invalidate-iterators! e)
  (let ((id (esek-id e)))
    (receive (where j) (esek-locate e i)
      (case where
        ((front) (set-esek-front! e (chunk-set (esek-front e) j x 1 1 id)))
        ((ifront) (set-esek-ifront! e (chunk-set (esek-ifront e) j x 1 1 id)))
        ((middle) (set-esek-middle! e (pt-set (located-middle e) j x 1 id)))
        ((iback) (set-esek-iback! e (chunk-set (esek-iback e) j x 1 1 id)))
        (else (set-esek-back! e (chunk-set (esek-back e) j x 1 1 id)))))))

;; Take ownership of whichever chunk holds element i, so that a caller
;; may write into its vector directly.
(define (esek-own-at! e i)
  (esek-invalidate-iterators! e)
  (let ((id (esek-id e)))
    (receive (where j) (esek-locate e i)
      (case where
        ((front) (set-esek-front! e (chunk-own (esek-front e) id)))
        ((ifront) (set-esek-ifront! e (chunk-own (esek-ifront e) id)))
        ((middle) (set-esek-middle! e (pt-own (located-middle e) j 1 id)))
        ((iback) (set-esek-iback! e (chunk-own (esek-iback e) id)))
        (else (set-esek-back! e (chunk-own (esek-back e) id)))))))

(define (esek-first e)
  (check-esek 'esek-first e)
  (when (fx= 0 (%esek-length e))
    (sek-argument-error 'esek-first "sequence is empty"))
  (esek-ref/who 'esek-first e 0))

(define (esek-last e)
  (check-esek 'esek-last e)
  (let ((n (%esek-length e)))
    (when (fx= 0 n)
      (sek-argument-error 'esek-last "sequence is empty"))
    (esek-ref/who 'esek-last e (fx- n 1))))

;; -------------------------------------------------------------- conversions

;; snapshot (section 3.6): install a fresh id, which strips ownership from
;; every chunk in the structure, then build the snapshot's tree from the
;; five parts, with the inner chunks folded into its middle sequence.
;;
;; A snapshot counts as a read: the inner chunks are pushed onto a
;; persistent copy of the middle sequence, and the sequence keeps its
;; shape, so live iterators stay valid.  The copy is left in `folded`,
;; and the version made negative, so that the next update adopts it;
;; until then a further snapshot reuses it.
(define (esek-snapshot e)
  (check-esek 'esek-snapshot e)
  (set-esek-id! e (fresh-id!))
  (let* ((v (esek-version e))
         (m (cond
             ((and (fx< v 0) (esek-folded e)))
             ((and (chunk-empty? (esek-ifront e)) (chunk-empty? (esek-iback e)))
              (esek-middle e))
             (else
              (let ((m (middle-with-inner e no-owner)))
                (set-esek-folded! e m)
                (set-esek-version! e (fxneg (fxabs v)))
                m)))))
    (psek-of-tree (pt-populate-sides (esek-front e) m (esek-back e) 0 no-owner))))

;; Take the snapshot and empty the sequence, so that the two structures
;; share no chunks.
(define (%esek-snapshot-and-clear! e)
  (esek-flush-inner! e)
  (set-esek-id! e (fresh-id!))
  (let ((s (psek-of-tree
            (pt-populate-sides (esek-front e) (esek-middle e) (esek-back e) 0 no-owner))))
    (%esek-clear! e)
    s))

(define (esek-snapshot-and-clear! e)
  (check-esek 'esek-snapshot-and-clear! e)
  (%esek-snapshot-and-clear! e))

;; edit (section 2.1): a fresh ephemeral sequence over the same immutable
;; structure.  The end chunks are shared, not copied; the first write to
;; one copies it.
(define (%psek-edit s)
  (let ((id (fresh-id!))
        (r (psek-rep s)))
    (cond
     ((not r) (new-esek id))
     ((rep-short? r)
      (%make-esek id (chunk-of-vector r (capacity-at 0) unit-measure id)
                  empty-chunk #f empty-chunk empty-chunk 1 #f))
     (else
      (%make-esek id (lvl-front r) empty-chunk (lvl-middle r) empty-chunk
                  (lvl-back r) 1 #f)))))

(define (psek-edit s)
  (check-psek 'psek-edit s)
  (%psek-edit s))

;; mode 'copy, the default, walks the elements, which costs O(n) but
;; leaves both structures with their own chunks.  Mode 'share leaves the
;; copy sharing chunks with e, which is O(1), and e loses ownership of
;; its chunks as well.
(define (esek-copy e #!key (mode 'copy))
  (check-esek 'esek-copy e)
  (case mode
    ((share)
     (set-esek-id! e (fresh-id!))
     (%make-esek (fresh-id!) (esek-front e) (esek-ifront e) (esek-middle e)
                 (esek-iback e) (esek-back e) 1 #f))
    ((copy)
     (let ((c (make-esek)))
       (esek-for-each e (lambda (x) (esek-add! c x)))
       c))
    (else (sek-type-error 'esek-copy "'share or 'copy" mode))))

(define (esek-become! e s)
  (let ((e* (%psek-edit s)))
    (esek-invalidate-iterators! e)
    (set-esek-id! e (esek-id e*))
    (set-esek-front! e (esek-front e*))
    (set-esek-ifront! e (esek-ifront e*))
    (set-esek-middle! e (esek-middle e*))
    (set-esek-iback! e (esek-iback e*))
    (set-esek-back! e (esek-back e*))))

;; Move the contents of e2 into e1 and empty e2.
(define (esek-assign! e1 e2)
  (check-esek 'esek-assign! e1)
  (check-esek 'esek-assign! e2)
  (unless (eq? e1 e2)
    (esek-become! e1 (%esek-snapshot-and-clear! e2))))

;; Every operation from here to `esek-drop!` empties its argument before
;; it builds the result, so each checks all of its arguments first: an
;; error raised after the emptying would lose the caller's elements.

;; Append the contents of other to e at the given end.  An ephemeral
;; other is emptied; a persistent one is of course untouched.
(define (esek-append! e other #!optional (side 'back))
  (check-esek 'esek-append! e)
  (unless (or (esek? other) (psek? other))
    (sek-type-error 'esek-append! "esek or psek" other))
  (check-side 'esek-append! side)
  (when (eq? e other)
    (sek-argument-error 'esek-append! "the two sequences must be distinct"))
  (append-esek! 'esek-append! e other side))

(define (append-esek! who e other side)
  (let ((n (if (esek? other) (%esek-length other) (rep-length (psek-rep other)))))
    (check-append-length who (%esek-length e) n)
    (let* ((o (if (esek? other) (%esek-snapshot-and-clear! other) other))
           (self (%esek-snapshot-and-clear! e)))
      (esek-become! e (if (eq? side 'front)
                          (append-psek who o self)
                          (append-psek who self o))))))

;; The concatenation of e1 and e2, as a new sequence; both are emptied.
(define (esek-concat! e1 e2)
  (check-esek 'esek-concat! e1)
  (check-esek 'esek-concat! e2)
  (when (eq? e1 e2)
    (sek-argument-error 'esek-concat! "the two sequences must be distinct"))
  (check-append-length 'esek-concat! (%esek-length e1) (%esek-length e2))
  (let* ((s1 (%esek-snapshot-and-clear! e1))
         (s2 (%esek-snapshot-and-clear! e2)))
    (%psek-edit (append-psek 'esek-concat! s1 s2))))

;; Split e at index i into two new sequences; e is emptied.
(define (esek-split! e i)
  (check-esek 'esek-split! e)
  (check-split-index 'esek-split! (%esek-length e) i)
  (receive (s1 s2) (psek-split (%esek-snapshot-and-clear! e) i)
    (values (%psek-edit s1) (%psek-edit s2))))

;; Split e at index i, keeping one part in e and returning the other:
;; 'back keeps the front part, 'front keeps the back part.
(define (esek-carve! e i #!optional (side 'back))
  (check-esek 'esek-carve! e)
  (check-split-index 'esek-carve! (%esek-length e) i)
  (check-side 'esek-carve! side)
  (receive (s1 s2) (psek-split (%esek-snapshot-and-clear! e) i)
    (if (eq? side 'back)
        (begin (esek-become! e s1) (%psek-edit s2))
        (begin (esek-become! e s2) (%psek-edit s1)))))

;; Truncate e at index i, keeping the front part ('front) or the back
;; part ('back).
(define (esek-take! e i #!optional (side 'front))
  (check-esek 'esek-take! e)
  (check-split-index 'esek-take! (%esek-length e) i)
  (check-side 'esek-take! side)
  (keep-part! e i side))

(define (esek-drop! e i #!optional (side 'front))
  (check-esek 'esek-drop! e)
  (check-split-index 'esek-drop! (%esek-length e) i)
  (check-side 'esek-drop! side)
  (keep-part! e i (if (eq? side 'front) 'back 'front)))

(define (keep-part! e i side)
  (let ((s (%esek-snapshot-and-clear! e)))
    (esek-become! e (if (eq? side 'front) (psek-take s i) (psek-drop s i)))))

;; ------------------------------------------------------------- traversal

(define (esek-for-each e proc)
  (check-esek 'esek-for-each e)
  (check-procedure 'esek-for-each proc)
  (let* ((birth (esek-iterator-born! e))
         (checking? (check-iterator-validity?))
         (call (lambda (x)
                 (when (and checking? (not (esek-unchanged? e birth)))
                   (raise-updated 'esek-for-each))
                 (proc x)))
         (front (esek-front e))
         (ifront (esek-ifront e))
         (middle (esek-middle e))
         (iback (esek-iback e))
         (back (esek-back e)))
    (chunk-for-each front 0 call)
    (chunk-for-each ifront 0 call)
    (pt-for-each middle 1 call)
    (chunk-for-each iback 0 call)
    (chunk-for-each back 0 call)))

(define (esek->list e)
  (check-esek 'esek->list e)
  (let ((acc '()))
    (esek-for-each e (lambda (x) (set! acc (cons x acc))))
    (reverse! acc)))

(define (esek->vector e)
  (check-esek 'esek->vector e)
  (let ((v (make-vector (%esek-length e) #f))
        (i 0))
    (esek-for-each e (lambda (x) (vector-set! v i x) (set! i (fx+ i 1))))
    v))

;; Pushed one at a time, which leaves the sequence owning its chunks.
(define (list->esek xs)
  (unless (list? xs) (sek-type-error 'list->esek "list" xs))
  (let ((e (make-esek)))
    (for-each (lambda (x) (esek-add! e x)) xs)
    e))
