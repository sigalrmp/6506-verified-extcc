module

public import Cslib.Algorithms.Lean.TimeM
public import ExtCC.Cost
public import ExtCC.ExtMem
public import ExtCC.Laws.TimeM

/-!
# Model streams

`ModelStream P C α` is the proof model's stream: a pure representation of a sequence of
records (a list behind a private constructor), not a model of the hardware. Algorithm
code treats it as opaque: the constructor and the underlying list are private to this
file, so the data should only be reachable through the charged stream operations.

The `ExtMem` instance below is the proof model: `ModelStream P C` with CSLib's
`TimeM ℕ`, charging each operation its field of `C`. It lives here because it needs the
private constructor.

`contents` exposes the list for *specifications and proofs only*. It is `noncomputable`,
so any executable definition that calls it fails to compile.

**Known hole (open):** the structure's `casesOn` stays public and compiles, so
`ModelStream.casesOn s id` reads the list for free. Hiding the definition instead
(`def ModelStream α := List α` without `@[expose]`) closes it, but hits a current
compiler limitation for modules: no computable function can take a hidden-type argument.
-/

public section

namespace ExtCC

open Cslib.Algorithms.Lean (TimeM)

/-- The proof model's stream of records, on machine `P` with operation costs `C`. `P` and
`C` are not used by the data; they are there so that the stream type determines the
`ExtMem` instance (memory size and charges). The constructor and field are private: code
outside this file can neither build a stream from a list nor read one back (but see the
`casesOn` hole in the module docstring). -/
structure ModelStream (P : Machine) (C : Costs) (α : Type) where
  private mk ::
  private data : List α

namespace ModelStream

variable {P : Machine} {C : Costs} {α : Type}

/-- The stream's records as a list, for stating and proving theorems. `noncomputable`
so that executable algorithm code cannot use it to read a stream for free. -/
noncomputable def contents (s : ModelStream P C α) : List α := s.data

/-- The number of records. Free, not charged: a real system stores a stream's length
alongside it. -/
def length (s : ModelStream P C α) : Nat := s.data.length

@[simp] theorem length_eq (s : ModelStream P C α) : s.length = s.contents.length := by
  unfold length contents; rfl

/-! ### The operations

Each operation does what its law in `ExtCC/Laws.lean` says, on the underlying list, and
charges (`TimeM.tick`) its field of `C` on the lengths of the streams it reads and
writes, inputs first. They are separate definitions, not written inside the instance,
because an instance's body is visible outside the file and so cannot use the private
constructor; these bodies are not. -/

/-- Stable sort by `key` (`List.mergeSort`). Charged `C.sortBy n n`. -/
def sortBy (key : α → Nat) (s : ModelStream P C α) :
    TimeM ℕ {t : ModelStream P C α //
      t.contents.Pairwise (fun a b => key a ≤ key b) ∧ t.length = s.length} := do
  TimeM.tick (C.sortBy s.length s.length)
  pure ⟨⟨s.data.mergeSort (fun a b => decide (key a ≤ key b))⟩, by
    refine ⟨?_, List.length_mergeSort _⟩
    have h := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (fun _ _ _ h₁ h₂ => by simp at *; omega) (fun a b => by simp; omega) s.data
    simpa [contents] using h⟩

/-- `List.filterMap`. Charged `C.filterMap` on input and output lengths. -/
def filterMap {β : Type} (f : α → Option β) (s : ModelStream P C α) :
    TimeM ℕ {t : ModelStream P C β // t.length ≤ s.length} := do
  let t : ModelStream P C β := ⟨s.data.filterMap f⟩
  TimeM.tick (C.filterMap s.length t.length)
  pure ⟨t, List.length_filterMap_le _ _⟩

/-- The first `⌊n/2⌋` records and the rest. Charged `C.split` on the input and both
halves. -/
def split (s : ModelStream P C α) :
    TimeM ℕ {p : ModelStream P C α × ModelStream P C α //
      p.1.length = s.length / 2 ∧ p.2.length = s.length - s.length / 2} := do
  TimeM.tick (C.split s.length (s.length / 2) (s.length - s.length / 2))
  pure ⟨(⟨s.data.take (s.length / 2)⟩, ⟨s.data.drop (s.length / 2)⟩), by
    exact ⟨by simp [length]; omega, by simp [length]⟩⟩

/-- `++`. Charged `C.append` on both inputs and the output. -/
def append (s t : ModelStream P C α) :
    TimeM ℕ {u : ModelStream P C α // u.length = s.length + t.length} := do
  TimeM.tick (C.append s.length t.length (s.length + t.length))
  pure ⟨⟨s.data ++ t.data⟩, List.length_append⟩

/-- Each `a` paired with the first `b` whose key matches (`List.find?`). Charged
`C.mergeJoin` on both inputs and the output. The sortedness proofs are not needed to
compute it. -/
def mergeJoin {β γ : Type} (keyA : α → Nat) (keyB : β → Nat) (f : α → Option β → γ)
    (as : ModelStream P C α) (bs : ModelStream P C β) :
    TimeM ℕ {t : ModelStream P C γ // t.length = as.length} := do
  TimeM.tick (C.mergeJoin as.length bs.length as.length)
  pure ⟨⟨as.data.map fun a => f a (bs.data.find? fun b => keyB b == keyA a)⟩,
    List.length_map _⟩

/-- The records, into memory. Charged `C.load n`. -/
def load (s : ModelStream P C α) : TimeM ℕ {l : List α // l.length = s.length} := do
  TimeM.tick (C.load s.length)
  pure ⟨s.data, rfl⟩

/-- A list from memory, as a stream. Charged `C.store n`. -/
def store (l : List α) : TimeM ℕ {s : ModelStream P C α // s.length = l.length} := do
  TimeM.tick (C.store l.length)
  pure ⟨⟨l⟩, rfl⟩

end ModelStream

/-- The proof model: `ModelStream P C` with CSLib's `TimeM ℕ`. Memory is `P.M`; sorted
means the records really are in key order. -/
instance {P : Machine} {C : Costs} : ExtMem (TimeM ℕ) (ModelStream P C) where
  memSize := P.M
  memSize_pos := P.M_pos
  length s := s.length
  isSortedBy key s := s.contents.Pairwise (fun a b => key a ≤ key b)
  sortBy := ModelStream.sortBy
  filterMap := ModelStream.filterMap
  split := ModelStream.split
  append := ModelStream.append
  mergeJoin keyA keyB f as bs _ _ := ModelStream.mergeJoin keyA keyB f as bs
  load s _ := ModelStream.load s
  store := ModelStream.store

/-! ### Lawfulness

The laws of `ExtCC/Laws.lean`, stated for the operations above. Each operation is a
`tick` followed by `pure` of the list its law names, so its returned value (`ret`) is
that list and every law holds by `rfl`. They are separate theorems, proved by the tactic
`rfl`, because the module system only lets a term-mode `rfl` (and an instance body)
unfold exposed definitions, and the operations and `contents` are not exposed. -/

namespace ModelStream

variable {P : Machine} {C : Costs} {α β γ : Type}

theorem contents_sortBy (key : α → Nat) (s : ModelStream P C α) :
    (sortBy key s).ret.1.contents = s.contents.mergeSort (fun a b => decide (key a ≤ key b)) :=
  by rfl

theorem contents_filterMap (f : α → Option β) (s : ModelStream P C α) :
    (filterMap f s).ret.1.contents = s.contents.filterMap f := by rfl

theorem contents_split_fst (s : ModelStream P C α) :
    (split s).ret.1.1.contents = s.contents.take (s.contents.length / 2) := by rfl

theorem contents_split_snd (s : ModelStream P C α) :
    (split s).ret.1.2.contents = s.contents.drop (s.contents.length / 2) := by rfl

theorem contents_append (s t : ModelStream P C α) :
    (append s t).ret.1.contents = s.contents ++ t.contents := by rfl

theorem contents_mergeJoin (keyA : α → Nat) (keyB : β → Nat) (f : α → Option β → γ)
    (as : ModelStream P C α) (bs : ModelStream P C β) :
    (mergeJoin keyA keyB f as bs).ret.1.contents =
      as.contents.map fun a => f a (bs.contents.find? fun b => keyB b == keyA a) := by rfl

theorem result_load (s : ModelStream P C α) : (load s).ret.1 = s.contents := by rfl

theorem contents_store (l : List α) : (store (P := P) (C := C) l).ret.1.contents = l := by rfl

end ModelStream

/-- The proof model is lawful, with `contents` as the spec view. `noncomputable` because
`contents` is: the instance is for proofs only. -/
noncomputable instance instLawfulModelStream {P : Machine} {C : Costs} :
    LawfulExtMem (TimeM ℕ) (ModelStream P C) where
  contents := ModelStream.contents
  length_eq := ModelStream.length_eq
  contents_sortBy := ModelStream.contents_sortBy
  contents_filterMap := ModelStream.contents_filterMap
  contents_split_fst := ModelStream.contents_split_fst
  contents_split_snd := ModelStream.contents_split_snd
  contents_append := ModelStream.contents_append
  contents_mergeJoin keyA keyB f as bs _ _ := ModelStream.contents_mergeJoin keyA keyB f as bs
  result_load s _ := ModelStream.result_load s
  contents_store := ModelStream.contents_store

/-! ### Costs

What each operation charges, for the I/O proofs. The I/O proofs unfold generic algorithm
code (which is exposed) into a chain of `ExtMem` operations joined by `>>=`; CSLib's
`time_bind` splits the cost of a chain into the costs of its steps, and the lemmas below
give each step's cost: its `Costs` field, applied to the lengths of the streams it reads
and writes. Stated with `ExtMem.sortBy` etc. and `ExtMem.length`, the form they take
after unfolding, so `simp` can use them. Each holds by `rfl` (in this file).

The `length_ret_*` lemmas give the lengths of the streams an operation returns, from its
size fact; the cost of a later step is stated with these lengths. `filterMap`'s output
length depends on the data, so it only has an inequality, `length_ret_filterMap_le`
(not `@[simp]`: the I/O proofs apply it explicitly, with the monotonicity of `scan`). -/

namespace ModelStream

variable {P : Machine} {C : Costs} {α β γ : Type}

@[simp] theorem time_sortBy (key : α → Nat) (s : ModelStream P C α) :
    (ExtMem.sortBy key s).time = C.sortBy (ExtMem.length s) (ExtMem.length s) := by rfl

@[simp] theorem time_filterMap (f : α → Option β) (s : ModelStream P C α) :
    (ExtMem.filterMap f s).time =
      C.filterMap (ExtMem.length s) (ExtMem.length (ExtMem.filterMap f s).ret.1) := by rfl

@[simp] theorem time_split (s : ModelStream P C α) :
    (ExtMem.split s).time =
      C.split (ExtMem.length s) (ExtMem.length s / 2) (ExtMem.length s - ExtMem.length s / 2) :=
  by rfl

@[simp] theorem time_append (s t : ModelStream P C α) :
    (ExtMem.append s t).time =
      C.append (ExtMem.length s) (ExtMem.length t) (ExtMem.length s + ExtMem.length t) := by rfl

@[simp] theorem time_mergeJoin (keyA : α → Nat) (keyB : β → Nat) (f : α → Option β → γ)
    (as : ModelStream P C α) (bs : ModelStream P C β) (ha : ExtMem.isSortedBy keyA as)
    (hb : ExtMem.isSortedBy keyB bs) :
    (ExtMem.mergeJoin keyA keyB f as bs ha hb).time =
      C.mergeJoin (ExtMem.length as) (ExtMem.length bs) (ExtMem.length as) := by rfl

@[simp] theorem time_load (s : ModelStream P C α) (h : ExtMem.length s ≤ ExtMem.memSize
    (ModelStream P C)) : (ExtMem.load s h).time = C.load (ExtMem.length s) := by rfl

@[simp] theorem time_store (l : List α) :
    (ExtMem.store (S := ModelStream P C) l).time = C.store l.length := by rfl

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
