# sek: catenable, splittable, transient sequences for CHICKEN Scheme

A CHICKEN Scheme implementation of

> Arthur Charguéraud and François Pottier.
> **A Catenable, Splittable, Transient Sequence Data Structure.**
> Proc. ACM Program. Lang. 10, ICFP, Article 308 (August 2026).
> <https://doi.org/10.1145/3828706>

ported from the Racket library `racket-sek`, which in turn follows the authors'
OCaml library [Sek](https://gitlab.inria.fr/fpottier/sek/).

A *transient* data structure is an ephemeral data structure, a persistent one,
and fast conversions between them.  You take a persistent snapshot when you
need one, and keep the speed of in-place updates everywhere else.

```scheme
(import sek)

(define p (list->psek '(1 2 3 4 5)))
(psek->list (psek-push-front p 0))   ; (0 1 2 3 4 5)
(psek->list p)                       ; (1 2 3 4 5) -- unchanged

(define e (psek-edit p))             ; switch to in-place updates
(esek-push-back! e 6)
(esek-set! e 0 'a)
(define q (esek-snapshot e))         ; and back
(psek->list q)                       ; (a 2 3 4 5 6)
(psek->list p)                       ; (1 2 3 4 5) -- still unchanged
```

## Installing and testing

```
chicken-install            # from this directory
chicken-install -test      # the same, then the test suite
csi -s tests/run.scm       # the test suite alone
```

The egg depends on `matchable`, `yasos`, `srfi-1` and `srfi-69`; the tests
also need `test` and `srfi-18`.

## What is here

| file | paper / racket-sek | contents |
| --- | --- | --- |
| `sek.scm` | `main.rkt` | the module: its interface, and the includes below |
| `sek-support.scm` | -- | the atomic slot claim of a persistent push, compiled without interrupts |
| `src/record.scm` | `unchecked.rkt` | records whose accessors the compiler inlines |
| `src/config.scm` | 4.1, `config.rkt` | chunk capacities, short-sequence threshold, conditions |
| `src/chunk.scm` | 3.3, `chunk.rkt` | transient chunks: circular support + view + ownership id |
| `src/ptree.scm` | 3.1--3.2, `ptree.rkt` | the Sek tree: push, pop, get, set, split, concat, merge |
| `src/persistent.scm` | 3.5, `persistent.rkt` | `psek`, with the compact form of short sequences |
| `src/ephemeral.scm` | 3.6, `ephemeral.rkt` | `esek`, with the inner front and back chunks |
| `src/segment.scm` | `segment.rkt` | runs of contiguous storage, used internally |
| `src/iterator.scm` | 5.4, `iterator.rkt` | first-class cursors, with invalidation checking |
| `src/generic.scm` | `generic.rkt` | the derived operations, on either flavor |
| `src/collection.scm` | — | the yasos-collections view, and printing |
| `src/check.scm` | Appendix A, `check.rkt` | the runtime validator |
| `tests/` | 4.2 | randomized differential tests, unit and error tests, a benchmark |

## The three ideas

**Ownership identifiers** (Section 2.4).  Chunks and ephemeral
sequences have an id.  If they match, the chunk is not shared and can
be written in place.  `esek-snapshot` gives the sequence a *fresh* id,
so every chunk in it no longer has an owner.

**Monotonic updates** (Section 3.3).  A chunk is a view onto a partially filled
circular buffer.  Filling a slot that lies outside every view cannot be
observed by anyone, so a persistent push can often write in place instead of
copying the chunk.

**Views** (Section 3.3).  A persistent pop just shrinks the view.  The
buffer is not modified , so the versions that still point at it keep
working.

On top of these sits the tree of Section 3.1: a level is a front chunk, a middle
sequence and a back chunk, where the middle sequence is the same structure one
level down, holding chunks of this level's items.  A density invariant on the
middle sequences keeps the depth logarithmic even after complex sequences of
splits and concatenations.

## Interface

**Persistent sequences.**  `psek?` `psek` `empty-psek` `psek-empty?`
`psek-length` `psek-cons` `psek-add` `psek-push-front` `psek-push-back`
`psek-pop-front` `psek-pop-back` (both return two values: the element and the
rest) `psek-first` `psek-last` `psek-ref` `psek-set` `psek-append` `psek-split`
(two values) `psek-take` `psek-drop` `psek->list` `list->psek` `psek->vector`
`vector->psek` `psek-for-each` `psek-map`

**Ephemeral sequences.**  `esek?` `esek` `make-esek` `esek-empty?`
`esek-length` `esek-cons!` `esek-add!` `esek-push-front!` `esek-push-back!`
`esek-pop-front!` `esek-pop-back!` `esek-first` `esek-last` `esek-ref`
`esek-set!` `esek->list` `list->esek` `esek->vector` `esek-for-each`, and the
in-place structural operations, which consume the sequences they are given:
`esek-append!` `esek-concat!` `esek-split!` `esek-carve!` `esek-take!`
`esek-drop!` `esek-assign!` `esek-clear!`

**Conversions.**  `esek-snapshot` `esek-snapshot-and-clear!` `psek-edit`
`(esek-copy e mode: 'copy)` (or `mode: 'share`)

**Iterators.**  `(sek-iterator s [i])` creates an iterator at index `i`
(default 0), where -1 and the length are the two sentinels.  Then
`sek-iter?` `sek-iter-index` `sek-iter-finished?` `sek-iter-get`
`(sek-iter-move! it ['forward | 'backward])` `sek-iter-reach!` `sek-iter-set!`.

```scheme
(define it (sek-iterator s))
(let loop ()
  (unless (sek-iter-finished? it)
    (print (sek-iter-get it))
    (sek-iter-move! it)
    (loop)))
```

Any update to an ephemeral sequence invalidates every iterator on it, and
using an invalidated iterator raises rather than reading stale storage.

**Operations on either flavor.**  These accept a `psek` or an `esek`, and the
ones that build a sequence return the flavor they were given:

`sek?` `sek-length` `sek-empty?` `sek-ref` `sek-first` `sek-last`
`sek->generator` `sek-for-each` `sek-for-each/index` `sek-fold-left`
`sek-fold-right` `sek-find` `sek-find-index` `sek-find-map` `sek-for-all?`
`sek-exists?` `sek-member?` `sek-memq?` `sek->list` `sek->vector` `sek-equal?`
`sek<?` `sek-hash` `sek-for-each2` `sek-fold-left2` `sek-fold-right2`
`sek-for-all2?` `sek-exists2?` `sek-map` `sek-map/index` `sek-map2`
`sek-filter` `sek-filter-map` `sek-partition` `sek-reverse` `sek-zip`
`sek-unzip` `sek-append*` `sek-append-map` `sek-sort` `sek-uniq` `sek-merge`
`sek-sub` `sek-take` `sek-drop` `sek-take-right` `sek-drop-right` `sek-insert`
`sek-delete` `sek-index-of` `sek-copy`, the bulk writes `esek-fill!`
`esek-copy!` `esek-map!` `esek-map/index!`, and the constructors `make-psek`
`build-psek` `build-esek` `generator->psek` `generator->esek`.

A *generator* is a procedure of no arguments that returns successive elements
and then an end-of-file object, as in SRFI 158 and yasos-collections.
Traversals run a contiguous run of storage at a time, so `sek-fold-left` and
`sek->generator` are much faster than repeated `sek-ref`.

**The yasos-collections view.**  `(sek->collection s)` wraps a sequence in a
yasos object, so it can be passed to code written against yasos-collections
(`reduce`, `map-elts`, `sort!`, ...).  There is one kind of view per flavor:
`psek->collection` and `esek->collection` build each one directly, and
`psek-collection?` and `esek-collection?` tell them apart.

Both kinds answer `collection?` `random-access?` `size` `gen-elts`
`gen-keys` `for-each-elt` `for-each-key` `elt-ref` `elt-take`
`elt-drop` `elt-slice` and `show`.  `random-access?` is #t for both:
in yasos-collections it means that indexed `elt-ref` works, and a
sequence does that in O(log n).  Only the ephemeral view implements
`elt-set!`.  The persistent view omits it and a call raises the
protocol's "operation not supported" error.  Code that updates in
place, such as `sort!`, can test `esek-collection?` first.  The
ephemeral view sees later updates to its sequence, and selections
return views of new sequences of the same flavor.

`sek-collection-sequence` recovers the sequence.  Two operations move a view
to the other flavor at the cost of the underlying conversion:
`(sek-collection-snapshot c)` gives a persistent view (`esek-snapshot`; a
persistent view is returned as it is), and `(sek-collection-edit c)` gives a
new ephemeral view that shares chunks with the original and copies each one
on its first update (`psek-edit`, or `esek-copy` in `share` mode).  Neither
view sees the other's later updates.

**Conditions.**  Every error is an `exn` condition with one more kind:
`type` (an argument of the wrong kind), `bounds` (an index or range outside the
sequence), or `arguments` (an empty sequence, an invalidated iterator, a
sequence updated during its own traversal).  All of these also carry the kind
`sek-usage`, tested by `sek-usage-error?`.  `sek-error?` tests for the kind
`sek`, which marks an inconsistent structure or a failed invariant.  The
`location` property names the operation the caller called.

**Testing hooks.**  Not part of the stable interface:
`(sek-configure! leaf-capacity: K node-capacity: K' short-threshold: T
overwrite-empty-slots?: b check-iterator-validity?: b)` changes the settings
of Section 4.1, and must be called before any sequence is built;
`sek-validate-psek`, `sek-validate-esek` and `sek-iter-check` run the
Appendix A validator.

## Costs

`n` is the length, `K` the chunk capacity, `T` the short-sequence threshold,
and `N` a bound on the length an ephemeral sequence reaches.

| operation | persistent | ephemeral |
| --- | --- | --- |
| `ref` | O(K log_K n) | O(K log_K n) |
| `set` | O(K log_K n) | O(K log_K n), O(log_K n) once the path is owned |
| `pop` | O(log_K n) | O(log_K N) amortized |
| `push` | O(K log_K n) | O(log_K N) amortized |
| `append`, `split` | O(K log_K n + log^2_K n) | O(K log_K n + log^2_K n) |
| `edit` | O(1), O(K) at length <= T | — |
| `snapshot` | - | O(K log_K n) |

## Testing

As in Section 4.2 of the paper, the randomized tests build long
scenarios over a pool of sequences that descend from one another by
snapshot and edit, compare every version against a list, and run the
Appendix A validator after every step.  That is what detects ownership
bugs: an in-place write to a chunk that some snapshot still observes
corrupts that snapshot.  They run at chunk capacities from 2 upwards,
so that the trees get deep and the cascading cases of push, pop, split
and merge are reached.  The suite also checks every operation against
the corresponding list operation, every error path (each operation
must name itself when given a bad argument), sequences doubled by
sharing up to the longest length allowed, lengths at the edges of each
representation, and threads sharing persistent sequences.

## Benchmarks

```
csc -O3 tests/bench.scm -o sek-bench && ./sek-bench [n]
```

At a million elements, CHICKEN 6.1, nanoseconds per operation:

| | esek | psek | list | vector |
| --- | ---: | ---: | ---: | ---: |
| push and pop at the back | 40 | 110 | -- | -- |
| push and pop at the front | 43 | 105 | 13 | -- |
| queue: push back, pop front | 42 | -- | -- | -- |
| traversal by fold, per element | 19 | 14 | 3 | 5 |
| `ref` at a random index | 123 | 130 | -- | 10 |
| `set` at a random index | 218 | 5500 | -- | -- |
| construction, per element | 43 | 33 | -- | -- |
| `sek-map`, per element | -- | 32 | -- | -- |
| append two halves | -- | 4150 | -- | -- |
| split at a random index | -- | 1100 | -- | -- |
| one change, then a snapshot | 600 | -- | -- | -- |

A persistent `set` copies one chunk per level, and each copy is kept
by the new version; most of its cost is CHICKEN's copying garbage
collector moving those chunks, and it falls to about 2 microseconds
with a larger initial heap (`-:hi1G`).  Copying a vector in CHICKEN
also costs a write barrier per slot, where Racket copies a block of
memory.

## Deviations from racket-sek

* Racket's sequence and `for` protocols (`in-sek`, `in-psek`, `in-esek`,
  `for/psek` and the other comprehensions, `sequence->psek`) are replaced by
  generators: `sek->generator`, `generator->psek`, `generator->esek`.
* Racket's `equal?` and hashing protocols have no counterpart: CHICKEN's
  `equal?` compares records slot by slot, so two equal sequences of different
  internal shape compare unequal under it.  Use `sek-equal?` and `sek-hash`.
  Serialization is not provided.
* CHICKEN cannot test a procedure's arity reliably, so a callback is checked to
  be a procedure and nothing more.
* Errors are CHICKEN conditions with the kinds described above, rather than
  Racket's `exn:fail:contract` and `exn:fail:sek`.
* `esek-copy` and `sek-copy` take `mode:` as a keyword; optional arguments
  are positional as in Racket.
* A persistent push claims its slot inside `sek-support`, which is compiled
  without interrupts, so no SRFI-18 thread switch can come between testing the
  support and advancing it; Racket uses a compare-and-swap.  As there, an
  ephemeral sequence may be read by several threads at once but updated by only
  one.
* Racket's checked and jitter builds, the conformance harness against the OCaml
  library, and the race fuzzer are not ported.
* The persistent representation is a record wrapping `#f`, a vector or a level,
  dispatched with `cond`, rather than a `define-datatype`: the datatype egg's
  `cases` builds an argument list on every dispatch, which cost more than the
  operations it dispatched.  The records use `define-fast-record`
  (`src/record.scm`) instead of `define-record-type`, whose accessors CHICKEN
  does not inline.

## License

GPL-3.
