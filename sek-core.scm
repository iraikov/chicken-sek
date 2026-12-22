;;
;; sek-core: the implementation of the sek library.
;;
;; Everything but the yasos-collections view: persistent and ephemeral
;; sequences, iterators and the derived operations, compiled without
;; CHICKEN's own checks (see the declaration below).  Programs import
;; `sek` (sek.scm), whose procedures check the number of their arguments
;; and call the ones here; this module is not part of the interface.
;;
;; Copyright 2026 Ivan Raikov.
;;
;; This program is free software: you can redistribute it and/or modify
;; it under the terms of the GNU General Public License as published by
;; the Free Software Foundation, either version 3 of the License, or (at
;; your option) any later version.
;;
;; This program is distributed in the hope that it will be useful, but
;; WITHOUT ANY WARRANTY; without even the implied warranty of
;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
;; General Public License for more details.
;;
;; A full copy of the GPL license can be found at
;; <http://www.gnu.org/licenses/>.
;;

(module sek-core

  (;; ---- persistent sequences (sections 3.1-3.5)
   psek? psek empty-psek psek-empty? psek-length
   psek-cons psek-add psek-push-front psek-push-back
   psek-pop-front psek-pop-back psek-first psek-last
   psek-ref psek-set psek-append psek-split psek-take psek-drop
   psek->list list->psek psek->vector vector->psek
   psek-for-each psek-map

   ;; ---- ephemeral sequences (section 3.6)
   esek? esek make-esek esek-empty? esek-length
   esek-cons! esek-add! esek-push-front! esek-push-back!
   esek-pop-front! esek-pop-back! esek-first esek-last
   esek-ref esek-set!
   esek-append! esek-concat! esek-split! esek-carve! esek-take! esek-drop!
   esek-clear! esek-assign!
   esek->list list->esek esek->vector esek-for-each

   ;; ---- conversions between the two flavors
   esek-snapshot esek-snapshot-and-clear! psek-edit esek-copy

   ;; ---- iterators (section 5.4)
   sek-iterator sek-iter? sek-iter-index sek-iter-finished?
   sek-iter-get sek-iter-move! sek-iter-reach! sek-iter-set!

   ;; ---- operations on either flavor
   sek? sek-length sek-empty? sek-ref sek-first sek-last
   sek->generator sek-for-each sek-for-each/index sek-fold-left sek-fold-right
   sek-find sek-find-index sek-find-map sek-for-all? sek-exists?
   sek-member? sek-memq? sek->list sek->vector sek-equal? sek<? sek-hash
   sek-for-each2 sek-fold-left2 sek-fold-right2 sek-for-all2? sek-exists2?
   sek-map sek-map/index sek-map2 sek-filter sek-filter-map sek-partition
   sek-reverse sek-zip sek-unzip sek-append* sek-append-map
   sek-sort sek-uniq sek-merge
   sek-sub sek-take sek-drop sek-take-right sek-drop-right
   sek-insert sek-delete sek-index-of sek-copy
   esek-fill! esek-copy! esek-map! esek-map/index!
   make-psek build-psek build-esek generator->psek generator->esek

   ;; ---- for the public module, sek.scm: not part of the interface
   show-sek sek-type-error sek-bounds-error natural?

   ;; ---- conditions
   sek-error? sek-usage-error?

   ;; ---- testing hooks: the tunable settings (section 4.1) and the
   ;; runtime validation of Appendix A.  Not part of the stable interface.
   sek-configure! sek-validate-psek sek-validate-esek sek-iter-check
   sek-check-block-copy)

  (import scheme
          (scheme base)
          (chicken base)
          (chicken fixnum)
          (chicken bitwise)
          (chicken condition)
          (only (chicken foreign) foreign-declare foreign-lambda*)
          (only (chicken sort) sort!)
          (only srfi-1 fold take reverse!)
          (only srfi-69 equal?-hash)
          matchable
          (chicken syntax)
          sek-support)

  (import-for-syntax scheme (chicken base))

  ;; The module is compiled without CHICKEN's own checks.  In safe code
  ;; every `vector-ref` and `vector-set!`, every record accessor and every
  ;; read of a global variable is a call into the runtime that checks its
  ;; arguments, and the library makes several of each on every push, pop
  ;; and access.  Unsafe code does them inline.
  ;;
  ;; What makes this safe is that no value from a caller reaches an
  ;; operation unchecked: every public procedure checks its arguments
  ;; itself (that each one does is tested in tests/errors.scm), and every
  ;; index the library computes is kept in range by the invariants that
  ;; sek-validate-psek and sek-validate-esek check.  A caller's own
  ;; procedures, such as the one given to sek-map, are compiled by the
  ;; caller and keep their checks.  The declaration does not affect code
  ;; outside the module.
  (declare (unsafe))

  (include "src/record.scm")
  (include "src/config.scm")
  (include "src/chunk.scm")
  (include "src/ptree.scm")
  (include "src/persistent.scm")
  (include "src/ephemeral.scm")
  (include "src/segment.scm")
  (include "src/iterator.scm")
  (include "src/generic.scm")
  (include "src/print.scm")
  (include "src/check.scm")

  )
