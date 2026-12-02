module

/-!
# The external-memory interface

`ExtMem m S` collects the stream operations that algorithm code may use. Algorithm code
is written generically, against `[Monad m] [ExtMem m S]`, so it never mentions a concrete
stream type or cost monad: a stream is a value of the abstract type `S α`, and the only
things the code can do with one are the methods below. In particular it cannot read a
stream's records except through `load`, and cannot discard a cost, because it never
sees how `m` records cost.

Instances supply the meaning:
* the proof model (`ModelStream` with `TimeM ℕ`, `ExtCC/Stream.lean`), where costs are
  charged and the theorems are proved;
* plain lists in `Id` (`ExtCCTest/ListInstance.lean`), which charge nothing, for tests;
* the simulated block device (`ExtCC/Device.lean`, instance in
  `ExtCC/Device/Instance.lean`), for benchmarks.

Each operation's budget is noted below; the class itself does not enforce it. The I/O
theorems assume the proof model's costs stay within these budgets (`WithinBudget`,
`ExtCC/Cost.lean`).
-/

public section

namespace ExtCC

/-- Stream operations available to algorithm code. `m` is the monad that carries cost,
and `S α` is the type of streams of records of type `α`. `m` is an `outParam`: each stream
type determines its monad, so callers never have to name `m`.

Operations that produce streams also return facts about their lengths (as subtypes).
Algorithm CC recurses on the edge count, and generic code has no other way to know that
its recursive calls are on smaller streams. Every instance must prove these facts. -/
class ExtMem (m : outParam (Type → Type)) (S : Type → Type) where
  /-- Memory size M, in records. Algorithm code needs it for the base-case check. -/
  memSize : Nat
  /-- M ≥ 1. Needed for termination: a stream that doesn't fit has at least 2 records,
  so both halves of a split are strictly smaller. -/
  memSize_pos : 0 < memSize
  /-- Number of records. Free: metadata stored alongside the stream. -/
  length {α : Type} : S α → Nat
  /-- "`s` is sorted by `key`." Abstract to algorithm code, which therefore cannot prove
  it: the only way to obtain a proof is from `sortBy`. `mergeJoin` demands one for each
  input, so an algorithm that forgets a sort does not compile. -/
  isSortedBy {α : Type} (key : α → Nat) : S α → Prop
  /-- Stable sort by a natural-number key: records with equal keys keep their relative
  order. Returns a proof that the result is sorted. Budget: a sort. -/
  sortBy {α : Type} (key : α → Nat) (s : S α) :
    m {t : S α // isSortedBy key t ∧ length t = length s}
  /-- Map and filter in one pass: each record `a` becomes `b` if `f a = some b` and is
  dropped if `f a = none`. Budget: a scan of the input and of the output. -/
  filterMap {α β : Type} (f : α → Option β) (s : S α) : m {t : S β // length t ≤ length s}
  /-- Split into the first `⌊n/2⌋` records and the rest (step 1 of Algorithm CC).
  Budget: a scan of the input and of each half. -/
  split {α : Type} (s : S α) :
    m {p : S α × S α // length p.1 = length s / 2 ∧ length p.2 = length s - length s / 2}
  /-- Concatenate two streams (step 5's union). Budget: a scan of each input and of the
  output. -/
  append {α : Type} (s t : S α) : m {u : S α // length u = length s + length t}
  /-- Left outer merge-join (relabeling, Section 3.2). Each record `a` of `as` produces
  `f a (some b)`, where `b` is the *first* record of `bs` with `keyB b = keyA a`, or
  `f a none` if there is none. Both inputs must be sorted, with proofs that can only come
  from `sortBy`. Duplicate keys in `bs` are allowed ("first match"), so a real one-pass
  merge and an in-memory lookup agree on every input this signature accepts.
  Budget: a scan of each input and of the output. -/
  mergeJoin {α β γ : Type} (keyA : α → Nat) (keyB : β → Nat) (f : α → Option β → γ)
    (as : S α) (bs : S β) (ha : isSortedBy keyA as) (hb : isSortedBy keyB bs) :
    m {t : S γ // length t = length as}
  /-- Read a stream into memory. Only allowed when it fits: this is the base case's one
  window onto the records. Budget: a scan. -/
  load {α : Type} (s : S α) (h : length s ≤ memSize) : m {l : List α // l.length = length s}
  /-- Write an in-memory list out as a stream (for the base case's result). Budget: a
  scan. -/
  store {α : Type} (l : List α) : m {s : S α // length s = l.length}

end ExtCC
