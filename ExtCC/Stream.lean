module

public import Cslib.Algorithms.Lean.TimeM
public import ExtCC.Cost
public import ExtCC.ExtMem
public import ExtCC.Laws.TimeM

/-!
# Model streams

`ModelStream P C α` is the proof model's stream: a list of records, not a model of the
hardware. The `ExtMem` instance below is the proof model: `ModelStream P C` with CSLib's
`TimeM ℕ`, where each operation computes the list function its law names and charges
(`TimeM.tick`) its field of `C`.
-/

@[expose] public section

namespace ExtCC

open Cslib.Algorithms.Lean (TimeM)

/-- The proof model's stream of records, on machine `P` with operation costs `C`. `P` and
`C` are not used by the data; they are there so that the stream type determines the
`ExtMem` instance (memory size and charges). -/
structure ModelStream (P : Machine) (C : Costs) (α : Type) where
  /-- The stream's records. -/
  contents : List α

/-- The proof model: `ModelStream P C` with CSLib's `TimeM ℕ`. Memory is `P.M`; sorted
means the records really are in key order; length is free (a real system stores it
alongside the stream). Each operation charges its field of `C` on the lengths of the
streams it reads and writes, inputs first. -/
instance {P : Machine} {C : Costs} : ExtMem (TimeM ℕ) (ModelStream P C) where
  memSize := P.M
  memSize_pos := P.M_pos
  length s := s.contents.length
  isSortedBy key s := s.contents.Pairwise (fun a b => key a ≤ key b)
  sortBy key s := do
    TimeM.tick (C.sortBy s.contents.length s.contents.length)
    pure ⟨⟨s.contents.mergeSort (fun a b => decide (key a ≤ key b))⟩,
      List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
        (fun _ _ _ h₁ h₂ => by simp at *; omega) (fun a b => by simp; omega) s.contents
        |>.imp (by simp), List.length_mergeSort _⟩
  filterMap f s := do
    let t : ModelStream P C _ := ⟨s.contents.filterMap f⟩
    TimeM.tick (C.filterMap s.contents.length t.contents.length)
    pure ⟨t, List.length_filterMap_le _ _⟩
  split s := do
    TimeM.tick (C.split s.contents.length (s.contents.length / 2)
      (s.contents.length - s.contents.length / 2))
    pure ⟨(⟨s.contents.take (s.contents.length / 2)⟩, ⟨s.contents.drop (s.contents.length / 2)⟩),
      by simp; omega, by simp⟩
  append s t := do
    TimeM.tick (C.append s.contents.length t.contents.length
      (s.contents.length + t.contents.length))
    pure ⟨⟨s.contents ++ t.contents⟩, List.length_append⟩
  mergeJoin keyA keyB f as bs _ _ := do
    TimeM.tick (C.mergeJoin as.contents.length bs.contents.length as.contents.length)
    pure ⟨⟨as.contents.map fun a => f a (bs.contents.find? fun b => keyB b == keyA a)⟩,
      List.length_map _⟩
  load s _ := do
    TimeM.tick (C.load s.contents.length)
    pure ⟨s.contents, rfl⟩
  store l := do
    TimeM.tick (C.store l.length)
    pure ⟨⟨l⟩, rfl⟩

/-- The proof model is lawful, with `contents` as the spec view. Each operation is a
`tick` followed by `pure` of the list its law names, so every law holds by `rfl`. -/
instance instLawfulModelStream {P : Machine} {C : Costs} :
    LawfulExtMem (TimeM ℕ) (ModelStream P C) where
  contents := ModelStream.contents
  length_eq _ := rfl
  contents_sortBy _ _ := rfl
  contents_filterMap _ _ := rfl
  contents_split_fst _ := rfl
  contents_split_snd _ := rfl
  contents_append _ _ := rfl
  contents_mergeJoin _ _ _ _ _ _ _ := rfl
  result_load _ _ := rfl
  contents_store _ := rfl

/-! ### Costs

What each operation charges, for the I/O proofs. The I/O proofs unfold generic algorithm
code into a chain of `ExtMem` operations joined by `>>=`; CSLib's `time_bind` splits the
cost of a chain into the costs of its steps, and the lemmas below give each step's cost:
its `Costs` field, applied to the lengths of the streams it reads and writes. Stated with
`ExtMem.sortBy` etc. and `ExtMem.length`, the form they take after unfolding, so `simp`
can use them. Each holds by `rfl`.

The `length_ret_*` lemmas give the lengths of the streams an operation returns, from its
size fact; the cost of a later step is stated with these lengths. `filterMap`'s output
length depends on the data, so it only has an inequality, `length_ret_filterMap_le`
(not `@[simp]`: the I/O proofs apply it explicitly, with the monotonicity of `scan`). -/

namespace ModelStream

variable {P : Machine} {C : Costs} {α β γ : Type}

@[simp] theorem time_sortBy (key : α → Nat) (s : ModelStream P C α) :
    (ExtMem.sortBy key s).time = C.sortBy (ExtMem.length s) (ExtMem.length s) := rfl

@[simp] theorem time_filterMap (f : α → Option β) (s : ModelStream P C α) :
    (ExtMem.filterMap f s).time =
      C.filterMap (ExtMem.length s) (ExtMem.length (ExtMem.filterMap f s).ret.1) := rfl

@[simp] theorem time_split (s : ModelStream P C α) :
    (ExtMem.split s).time =
      C.split (ExtMem.length s) (ExtMem.length s / 2) (ExtMem.length s - ExtMem.length s / 2) :=
  rfl

@[simp] theorem time_append (s t : ModelStream P C α) :
    (ExtMem.append s t).time =
      C.append (ExtMem.length s) (ExtMem.length t) (ExtMem.length s + ExtMem.length t) := rfl

@[simp] theorem time_mergeJoin (keyA : α → Nat) (keyB : β → Nat) (f : α → Option β → γ)
    (as : ModelStream P C α) (bs : ModelStream P C β) (ha : ExtMem.isSortedBy keyA as)
    (hb : ExtMem.isSortedBy keyB bs) :
    (ExtMem.mergeJoin keyA keyB f as bs ha hb).time =
      C.mergeJoin (ExtMem.length as) (ExtMem.length bs) (ExtMem.length as) := rfl

@[simp] theorem time_load (s : ModelStream P C α) (h : ExtMem.length s ≤ ExtMem.memSize
    (ModelStream P C)) : (ExtMem.load s h).time = C.load (ExtMem.length s) := rfl

@[simp] theorem time_store (l : List α) :
    (ExtMem.store (S := ModelStream P C) l).time = C.store l.length := rfl

@[simp] theorem length_ret_sortBy (key : α → Nat) (s : ModelStream P C α) :
    ExtMem.length (ExtMem.sortBy key s).ret.1 = ExtMem.length s :=
  (ExtMem.sortBy key s).ret.2.2

theorem length_ret_filterMap_le (f : α → Option β) (s : ModelStream P C α) :
    ExtMem.length (ExtMem.filterMap f s).ret.1 ≤ ExtMem.length s :=
  (ExtMem.filterMap f s).ret.2

@[simp] theorem length_ret_split_fst (s : ModelStream P C α) :
    ExtMem.length (ExtMem.split s).ret.1.1 = ExtMem.length s / 2 :=
  (ExtMem.split s).ret.2.1

@[simp] theorem length_ret_split_snd (s : ModelStream P C α) :
    ExtMem.length (ExtMem.split s).ret.1.2 = ExtMem.length s - ExtMem.length s / 2 :=
  (ExtMem.split s).ret.2.2

@[simp] theorem length_ret_append (s t : ModelStream P C α) :
    ExtMem.length (ExtMem.append s t).ret.1 = ExtMem.length s + ExtMem.length t :=
  (ExtMem.append s t).ret.2

@[simp] theorem length_ret_mergeJoin (keyA : α → Nat) (keyB : β → Nat)
    (f : α → Option β → γ) (as : ModelStream P C α) (bs : ModelStream P C β)
    (ha : ExtMem.isSortedBy keyA as) (hb : ExtMem.isSortedBy keyB bs) :
    ExtMem.length (ExtMem.mergeJoin keyA keyB f as bs ha hb).ret.1 = ExtMem.length as :=
  (ExtMem.mergeJoin keyA keyB f as bs ha hb).ret.2

/-- `load` returns an in-memory list, not a stream, but its length is just as fixed. -/
@[simp] theorem length_ret_load (s : ModelStream P C α)
    (h : ExtMem.length s ≤ ExtMem.memSize (ModelStream P C)) :
    (ExtMem.load s h).ret.1.length = ExtMem.length s :=
  (ExtMem.load s h).ret.2

@[simp] theorem length_ret_store (l : List α) :
    ExtMem.length (ExtMem.store (S := ModelStream P C) l).ret.1 = l.length :=
  (ExtMem.store (S := ModelStream P C) l).ret.2

end ModelStream

end ExtCC
