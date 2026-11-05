module

public import ExtCC.ExtMem

/-!
# Laws for the stream interface

Correctness proofs about generic algorithm code (`relabel`, `contract`, `cc`) need to know
what each `ExtMem` operation *does*, not just its type. This file states that, for proofs
only. Algorithm files do not import it, and their signatures only ask for
`[Monad m] [ExtMem m S]`, so algorithm code still cannot read a stream or discard a charge.

Two classes:

* `MonadResult m`: read off the value a computation in `m` returns, ignoring whatever else
  `m` records (for the cost monad, the cost). Its two laws say `result` commutes with
  `pure` and `>>=`, i.e. it is a monad morphism to `Id` (CSLib: `IsMonadHom m Id`). Kept
  separate from the stream laws so proofs about plain monadic code can use it alone.
* `LawfulExtMem m S`: a spec view `contents : S α → List α` of each stream, and one law
  per operation saying what it does to `contents`, in terms of the matching `List`
  function. These are the "primitives are correct" assumptions of the project's theorems,
  stated once, as explicit hypotheses.

The monad must be lawful (`LawfulMonad m`), so proofs can rewrite `do` blocks.

Choices in the laws:
* `sortBy` is pinned down exactly, as `List.mergeSort` by key. This does not constrain
  how an instance sorts: a stable sort's output is unique, so any stable sort satisfies
  it.
* `mergeJoin` is first-match: each `a` meets the first `b` with a matching key
  (`List.find?`), the semantics in `ExtMem`.
* `isSortedBy` gets no law: the `mergeJoin` law holds whenever its sortedness arguments
  exist, and correctness proofs never need to unpack them.

Instances: `MonadResult` for `Id` here, and for CSLib's `TimeM` in
`ExtCC/Laws/TimeM.lean`. The list test instance and the proof model (`ModelStream` with
the `TimeM`-based cost monad) prove the stream laws. The simulated device is not proved
lawful; its tests check it against the laws instead.
-/

public section

namespace ExtCC

/-- Read off the value a computation returns, ignoring anything else `m` records. For
proofs only. The laws make `result` a monad morphism to `Id`. -/
class MonadResult (m : Type → Type) [Monad m] where
  /-- The value returned. -/
  result {α : Type} : m α → α
  result_pure {α : Type} (a : α) : result (pure a : m α) = a
  result_bind {α β : Type} (x : m α) (f : α → m β) :
    result (x >>= f) = result (f (result x))

instance : MonadResult Id where
  result := Id.run
  result_pure _ := rfl
  result_bind _ _ := rfl

open MonadResult in
/-- What each stream operation does, stated on a spec view `contents` of the streams. -/
class LawfulExtMem (m : outParam (Type → Type)) (S : Type → Type) [Monad m] [LawfulMonad m]
    [MonadResult m] [ExtMem m S] where
  /-- The records of a stream, in order. Spec only. -/
  contents {α : Type} : S α → List α
  /-- `length` is the number of records. -/
  length_eq {α : Type} (s : S α) : ExtMem.length s = (contents s).length
  /-- `sortBy` is a stable sort by `key`. -/
  contents_sortBy {α : Type} (key : α → Nat) (s : S α) :
    contents (result (ExtMem.sortBy key s)).1 =
      (contents s).mergeSort (fun a b => decide (key a ≤ key b))
  /-- `filterMap` is `List.filterMap`. -/
  contents_filterMap {α β : Type} (f : α → Option β) (s : S α) :
    contents (result (ExtMem.filterMap f s)).1 = (contents s).filterMap f
  /-- `split` gives the first `⌊n/2⌋` records ... -/
  contents_split_fst {α : Type} (s : S α) :
    contents (result (ExtMem.split s)).1.1 = (contents s).take ((contents s).length / 2)
  /-- ... and the rest. -/
  contents_split_snd {α : Type} (s : S α) :
    contents (result (ExtMem.split s)).1.2 = (contents s).drop ((contents s).length / 2)
  /-- `append` is `++`. -/
  contents_append {α : Type} (s t : S α) :
    contents (result (ExtMem.append s t)).1 = contents s ++ contents t
  /-- `mergeJoin` pairs each `a` with the first `b` whose key matches, if any. -/
  contents_mergeJoin {α β γ : Type} (keyA : α → Nat) (keyB : β → Nat) (f : α → Option β → γ)
    (as : S α) (bs : S β) (ha : ExtMem.isSortedBy keyA as) (hb : ExtMem.isSortedBy keyB bs) :
    contents (result (ExtMem.mergeJoin keyA keyB f as bs ha hb)).1 =
      (contents as).map fun a => f a ((contents bs).find? fun b => keyB b == keyA a)
  /-- `load` reads the records. -/
  result_load {α : Type} (s : S α) (h : ExtMem.length s ≤ ExtMem.memSize S) :
    (result (ExtMem.load s h)).1 = contents s
  /-- `store` writes the records. -/
  contents_store {α : Type} (l : List α) : contents (result (ExtMem.store (S := S) l)).1 = l

/-- `result` commutes with `<$>`. Follows from the class laws because `m` is lawful
(`f <$> x = x >>= pure ∘ f`). -/
@[simp] theorem MonadResult.result_map {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadResult m] {α β : Type} (f : α → β) (x : m α) :
    MonadResult.result (f <$> x) = f (MonadResult.result x) := by
  rw [← bind_pure_comp, MonadResult.result_bind]
  exact MonadResult.result_pure _

-- The laws as simp lemmas, so `simp` can push `result` and `contents` through algorithm
-- code one operation at a time. Not `length_eq`: size facts are stated with
-- `ExtMem.length`, and rewriting it away would stop them from matching.
attribute [simp] MonadResult.result_pure MonadResult.result_bind
  LawfulExtMem.contents_sortBy LawfulExtMem.contents_filterMap
  LawfulExtMem.contents_split_fst LawfulExtMem.contents_split_snd
  LawfulExtMem.contents_append LawfulExtMem.contents_mergeJoin
  LawfulExtMem.result_load LawfulExtMem.contents_store

end ExtCC
