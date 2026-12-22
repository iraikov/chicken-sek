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
| `sek.scm` | `main.rkt` | the public module: `src/api.scm` and `src/collection.scm` |
| `sek-core.scm` | -- | the implementation, compiled without CHICKEN's checks: the includes below |
| `sek-support.scm` | -- | the atomic slot claim of a persistent push, compiled without interrupts |
| `src/api.scm` | -- | the public procedures, as wrappers that CHICKEN checks for argument count |
| `src/record.scm` | `unchecked.rkt` | the internal records, as tagged vectors whose accessors the compiler inlines |
| `src/config.scm` | 4.1, `config.rkt` | chunk capacities, short-sequence threshold, conditions |
| `src/chunk.scm` | 3.3, `chunk.rkt` | transient chunks: circular support + view + ownership id |
| `src/ptree.scm` | 3.1--3.2, `ptree.rkt` | the Sek tree: push, pop, get, set, split, concat, merge |
| `src/persistent.scm` | 3.5, `persistent.rkt` | `psek`, with the compact form of short sequences |
| `src/ephemeral.scm` | 3.6, `ephemeral.rkt` | `esek`, with the inner front and back chunks |
| `src/segment.scm` | `segment.rkt` | runs of contiguous storage, used internally |
| `src/iterator.scm` | 5.4, `iterator.rkt` | first-class cursors, with invalidation checking |
| `src/generic.scm` | `generic.rkt` | the derived operations, on either flavor |
| `src/print.scm` | -- | the printed form of sequences and iterators |
| `src/collection.scm` | -- | the yasos-collections view, in the public module |
| `src/check.scm` | Appendix A, `check.rkt` | the runtime validator |
| `tests/` | 4.2 | randomized differential tests, unit and error tests, a benchmark |
| `examples/` | -- | queues built on sequences, compared with the `queues` egg |

The implementation, `sek-core`, is compiled with `(declare (unsafe))`, so
CHICKEN does not check its vector accesses, its record accesses or the
number of arguments its procedures receive; in safe code each of those is
a call into the runtime, and together they are about half of the
instructions of a push and a pop.  Every public procedure checks its own arguments instead, and the
public module `sek` defines each one as a wrapper that CHICKEN does check
for the number of its arguments.  A misuse is therefore an error, never a
crash: `tests/fuzz.scm` calls every public procedure with random arguments
of every kind, and fails on any error that the library did not raise
itself.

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
Appendix A validator; `(sek-check-block-copy)` checks that the C routine
that copies chunks keeps its values across a garbage collection, and
returns `#t`.  It does not call the collector: it allocates until a
collection has moved the objects it copied.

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

## Example: queues

`examples/sek-queue.scm` builds two queues on sequences, each a few lines
of aliases:

```scheme
;; a mutable queue is an ephemeral sequence
(define (make-squeue) (make-esek))
(define (squeue-add! q x) (esek-push-back! q x))     ; at the back
(define (squeue-remove! q) (esek-pop-front! q))      ; from the front
(define (squeue-append! q other) (esek-append! q other))
(define (squeue-snapshot q) (esek-snapshot q))       ; an immutable copy

;; a persistent queue is a persistent sequence
(define (fqueue-add q x) (psek-push-back q x))       ; a new queue
(define (fqueue-remove q) (psek-pop-front q))        ; the front and the rest
```

The mutable queue has the interface of the `queues` egg (`make-squeue`,
`squeue-add!`, `squeue-remove!`, `squeue-first`, `squeue-last`,
`squeue-length`, `squeue-push-back!`, ...), plus indexing, removal from the
back, joining and taking the front part in O(log n), and snapshots.  The
persistent queue returns a new queue from every operation, as a functional
queue in Standard ML or OCaml does, and every old version stays valid.

`examples/queue-demo.scm` runs the same breadth-first search with both
libraries and times them, with queues of a million elements, in
nanoseconds per operation, the lower of two runs:

```
chicken-install queues
csc -O3 examples/queue-demo.scm -o queue-demo && ./queue-demo [n]
```

| | `queues` egg | sequence queue |
| --- | ---: | ---: |
| add n, then remove n | 36 | 43 |
| add and remove, at length 1000 | 33 | 45 |
| length | 15 | 30 |
| to a list, per element | 77 | 51 |
| element in the middle | 43,000,000 | 80 |
| join two queues of 500,000 | 39,000,000 | 2,100 |
| add one, then an immutable copy | 78,000,000 | 163 |

The `queues` egg is a linked list with a pointer to its last pair, and it
is a little faster, by about a fifth, at what a first-in, first-out queue
does most: adding at the back and removing from the front.  Anything else costs it a
walk of the whole queue: it has no indexing, joining moves the elements
one at a time, and an immutable copy copies every element.  A sequence
queue does those in O(log n), so it is the better choice when a program
also reads inside the queue, joins or splits queues, keeps old states for
backtracking or undo, or hands copies of a queue to other threads.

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
representation, threads sharing persistent sequences, the queue example,
and random calls to every public procedure with arguments of every kind.

## Benchmarks

```
csc -O3 tests/bench.scm -o sek-bench && ./sek-bench [n]
```

At a million elements, CHICKEN 6.1 on an AMD Ryzen 7 7730U, default heap
settings, nanoseconds per operation, the lower of two runs of the script.
The random indices are spread over the whole sequence:

| | esek | psek | list | vector |
| --- | ---: | ---: | ---: | ---: |
| push and pop at the back | 42 | 81 | -- | -- |
| push and pop at the front | 47 | 85 | 12 | -- |
| queue: push back, pop front | 45 | -- | -- | -- |
| traversal by fold, per element | 31 | 11 | 3 | 5 |
| `ref` at a random index | 157 | 149 | -- | 10 |
| `set` at a random index | 264 | 2500 | -- | -- |
| construction, per element | 35 | 25 | -- | -- |
| `sek-map`, per element | -- | 29 | -- | -- |
| append two halves | -- | 1600 | -- | -- |
| split at a random index | -- | 530 | -- | -- |
| one change, then a snapshot | 325 | -- | -- | -- |

A random `ref` or `set` mostly waits on memory: each level of the tree
is a cache miss, which is why a random read of a plain vector of this
size costs 10 ns against 5 ns per element in order.

### Heap size

A persistent `set` copies one chunk per level, and the new version keeps
each copy, so its cost depends on the garbage collector.  CHICKEN's major
collection copies every live object, and by default CHICKEN grows the
heap only when less than 4 MB would be free after a collection.  A
program that holds a lot of data therefore collects often, and each
collection copies all of it.  The fix is to give the heap more free
space with the runtime option `-:hfSIZE` (the free space to keep after a
major collection) or `-:hiSIZE` (the initial heap size), placed before
the program's own arguments:

```
./program -:hi1G args...
```

For 200,000 persistent sets on a million-element sequence:

| | default | `-:hf16M` | `-:hf64M` | `-:hi1G` |
| --- | ---: | ---: | ---: | ---: |
| a program holding only the sequence | 3900 to 4200 | 1880 | 1900 to 1940 | 1600 |
| this script, holding 45 MB of other data | 2400 to 2440 | 2690 to 2770 | 2260 to 2480 | 1830 to 1845 |

A range gives the lowest and the highest of two runs; the figures can vary
more than that from run to run, with the state of the heap when the loop
starts.  More free space helps most when the data the program holds is
small next to it, and a large initial heap helps in either case.

The same option speeds up an ephemeral sequence that grows large: 10^6
pushes and pops take 44 ns each with `-:hf16M`, against 58 ns by default.
The operations that do not keep what they allocate, such as `ref`, split
and append, are not affected.

### Compared with the OCaml and Racket libraries

The same scenarios, written for each library with the same random indices
and run on the same machine, one after another, twice.  The OCaml library is
built in its release configuration with OCaml 4.14.1 (no flambda).
racket-sek runs on Racket 8.10 CS, which lacks `unsafe-vector*-set/copy`;
the one use of it was replaced by `make-vector` and `vector-copy!`.  CHICKEN
runs with the default heap, and with `-:hf16M` in the last column.  Each
figure is the lower of the two runs, or the range where they differed by
more than 15 percent; nanoseconds per operation:

| | OCaml | Racket | CHICKEN | CHICKEN, `-:hf16M` |
| --- | ---: | ---: | ---: | ---: |
| psek `ref` at a random index | 126 | 88 to 111 | 124 | 117 to 173 |
| psek `set` at a random index | 1621 | 1285 to 1690 | 4160 | 1885 |
| psek append two halves | 700 | 1000 | 1900 | 1600 |
| psek split at a random index | 381 | 180 | 535 | 525 |
| psek push and pop | 30 | 22 | 86 | 82 |
| esek `set` at a random index | 184 | 115 to 146 | 286 to 345 | 230 |
| esek push and pop | 13 | 10 | 60 | 45 |
| edit, 1000 sets, snapshot, per set | 928 | 560 | 1050 | 1110 |

All three allocate about the same for a persistent `set`: 248 words in
Racket and 333 in OCaml, by their own counters, and by the sizes of its
objects about as much in this library.  A random `ref` costs the same in
all three, and with room in the heap CHICKEN's `set` is close to the
others.  The gap is widest on the operations that do little work and
allocate little, push and pop above all, where the cost is the procedure
calls of compiled CHICKEN code.  Compiled with CHICKEN's checks, this
library executed 1.5 to 2 times as many instructions per operation: 1688
against 898 for a random `ref`, and 1124 against 539 for an ephemeral push
and pop.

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
* The internal procedures return one value where racket-sek returns several,
  since CHICKEN returns multiple values through the runtime at the cost of a
  closure and a call; the public interface is the same.
* The persistent representation is a record wrapping `#f`, a vector or a level,
  dispatched with `cond`, rather than a `define-datatype`: the datatype egg's
  `cases` builds an argument list on every dispatch, which cost more than the
  operations it dispatched.  The internal records are tagged vectors
  (`src/record.scm`) instead of `define-record-type`, whose accessors CHICKEN
  does not inline.

## License

GPL-3.
