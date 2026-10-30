module

public import ExtCC.ExtMem
public import ExtCC.Laws

/-!
# A list-backed `ExtMem` instance, for testing

`TestStream M α` is a plain list of records, with memory size `M`. Its `ExtMem` instance
runs in `Id` and charges nothing. It exists so that generic algorithm code can be run on
small hand-built inputs. It is *not* the proof model: it lives in the test library, and
its fields are public so test code can build inputs and read outputs directly.

`isSortedBy` is the real definition (keys in non-decreasing order), so `sortBy` has to
prove it. `mergeJoin` is implemented as a lookup (the first record of `bs` with a
matching key), which is what a one-pass merge computes on sorted inputs.

The instance is lawful (`LawfulExtMem`, with `contents := toList`): each operation is
literally the `List` function its law names, so every law holds by `rfl`.
-/

@[expose] public section

namespace ExtCC

/-- A stream for testing: just a list. `M` is the memory size, in records. -/
structure TestStream (M : Nat) (α : Type) where
  /-- The records. -/
  toList : List α

instance {M : Nat} [NeZero M] : ExtMem Id (TestStream M) where
  memSize := M
  memSize_pos := Nat.pos_of_ne_zero (NeZero.ne M)
  length s := s.toList.length
  isSortedBy key s := s.toList.Pairwise (fun a b => key a ≤ key b)
  sortBy key s :=
    ⟨⟨s.toList.mergeSort (fun a b => decide (key a ≤ key b))⟩, by
      refine ⟨?_, List.length_mergeSort _⟩
      have h := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
        (fun _ _ _ h₁ h₂ => by simp at *; omega) (fun a b => by simp; omega) s.toList
      simpa using h⟩
  filterMap f s := ⟨⟨s.toList.filterMap f⟩, List.length_filterMap_le _ _⟩
  split s :=
    ⟨(⟨s.toList.take (s.toList.length / 2)⟩, ⟨s.toList.drop (s.toList.length / 2)⟩), by
      constructor <;> simp <;> omega⟩
  append s t := ⟨⟨s.toList ++ t.toList⟩, List.length_append⟩
  mergeJoin keyA keyB f as bs _ _ :=
    ⟨⟨as.toList.map fun a => f a (bs.toList.find? fun b => keyB b == keyA a)⟩,
      List.length_map _⟩
  load s _ := ⟨s.toList, rfl⟩
  store l := ⟨⟨l⟩, rfl⟩

instance instLawfulTestStream {M : Nat} [NeZero M] : LawfulExtMem Id (TestStream M) where
  contents s := s.toList
  length_eq _ := rfl
  contents_sortBy _ _ := rfl
  contents_filterMap _ _ := rfl
  contents_split_fst _ := rfl
  contents_split_snd _ := rfl
  contents_append _ _ := rfl
  contents_mergeJoin _ _ _ _ _ _ _ := rfl
  result_load _ _ := rfl
  contents_store _ := rfl

end ExtCC

/-! ## Sanity checks on the instance -/

namespace ExtCC.TestStream

/-- Run a test-instance computation and read off the resulting list. -/
def run {α : Type} {P : TestStream 4 α → Prop} (x : Id {t : TestStream 4 α // P t}) :
    List α :=
  (Id.run x).1.toList

-- `sortBy` is stable: records with equal keys keep their order.
#guard run (ExtMem.sortBy Prod.fst (⟨[(3, 0), (1, 1), (3, 2), (1, 3)]⟩ : TestStream 4 _))
  == [(1, 1), (1, 3), (3, 0), (3, 2)]

-- The lawful instance uses only Lean's standard axioms (from `simp` in the `ExtMem`
-- instance's proofs); in particular no `sorryAx`.
/-- info: 'ExtCC.instLawfulTestStream' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms instLawfulTestStream

-- `split` gives the first ⌊n/2⌋ records and the rest.
#guard (Id.run (ExtMem.split (⟨[1, 2, 3, 4, 5]⟩ : TestStream 4 Nat))).1.1.toList == [1, 2]
#guard (Id.run (ExtMem.split (⟨[1, 2, 3, 4, 5]⟩ : TestStream 4 Nat))).1.2.toList == [3, 4, 5]

end ExtCC.TestStream
