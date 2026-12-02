module

import ExtCC.CC
meta import ExtCC.CC
import ExtCC.Stream
meta import ExtCC.Stream
import ExtCCTest.ListInstance
meta import ExtCCTest.ListInstance
import ExtCC.Laws

/-!
# Tests: the proof-model instance runs

`ModelStream P C` with `TimeM ℕ` is computable, so generic code runs on it. These tests
check that each operation tested charges what `budget` says, and that `cc` on the
proof model computes exactly the same forest as on the list test instance (both
implement the same list operations, so the outputs should be equal as lists, not just
up to permutation). Also: the lawful instance uses only standard axioms.
-/

open ExtCC Cslib.Algorithms.Lean

/-- The smallest machine allowed: M = 3, B = 1, k = 2, c = 2. -/
def tiny : Machine :=
  { M := 3, B := 1, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- A small machine with 2-record blocks: M = 8, B = 2, k = 3, c = 2. -/
def small : Machine :=
  { M := 8, B := 2, k := 3, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- Streams on `tiny`, each operation costing exactly its budget. -/
abbrev TinyS := ModelStream tiny (budget tiny)
/-- Streams on `small`, each operation costing exactly its budget. -/
abbrev SmallS := ModelStream small (budget small)

example : ExtMem (TimeM ℕ) SmallS := inferInstance

/-! ## Costs, on `small` (⌈n/2⌉ blocks per scan) -/

-- `store` of 5 records: ⌈5/2⌉ = 3.
#guard (ExtMem.store (S := SmallS) [1, 2, 3, 4, 5]).time == 3

-- `store` 9 (5), then `sortBy` 9: `small.sort 9` = 2 · 5 · (1 + 1) = 20.
#guard (do
  let ⟨s, _⟩ ← ExtMem.store (S := SmallS) (List.range 9)
  let _ ← ExtMem.sortBy id s : TimeM ℕ Unit).time == 5 + 20

-- `store` 6 (3), then `filterMap` keeping the 3 evens: scan 6 + scan 3 = 3 + 2.
#guard (do
  let ⟨s, _⟩ ← ExtMem.store (S := SmallS) (List.range 6)
  let _ ← ExtMem.filterMap (fun x => if x % 2 == 0 then some x else none) s
  : TimeM ℕ Unit).time == 3 + (3 + 2)

-- `store` 5 (3), then `split` into 2 + 3: scan 5 + scan 2 + scan 3 = 3 + 1 + 2.
#guard (do
  let ⟨s, _⟩ ← ExtMem.store (S := SmallS) (List.range 5)
  let _ ← ExtMem.split s : TimeM ℕ Unit).time == 3 + (3 + 1 + 2)

-- `store` 3 and 4 (2 + 2), then `append`: scan 3 + scan 4 + scan 7 = 2 + 2 + 4.
#guard (do
  let ⟨s, _⟩ ← ExtMem.store (S := SmallS) [1, 2, 3]
  let ⟨t, _⟩ ← ExtMem.store (S := SmallS) [4, 5, 6, 7]
  let _ ← ExtMem.append s t : TimeM ℕ Unit).time == (2 + 2) + (2 + 2 + 4)

/-! ## `cc` on the proof model -/

/-- Store `E` on `tiny`, run `cc`, and read the forest back if it fits in memory. Also
returns the cost of `cc` alone (without the initial `store` and final `load`). -/
def runModel (E : List (Nat × Nat)) : Option (List (Nat × Nat)) × Nat :=
  let x : TimeM ℕ (Option (List (Nat × Nat))) := do
    let ⟨s, _⟩ ← ExtMem.store (S := TinyS) E
    let ⟨F, _⟩ ← cc s
    if h : ExtMem.length F ≤ ExtMem.memSize TinyS then
      let ⟨l, _⟩ ← ExtMem.load F h
      pure (some l)
    else pure none
  let F := x.ret
  (F, x.time - tiny.scan E.length - (F.map (·.length)).getD 0)

/-- `cc E` on the list test instance, with the same memory size as `tiny`. -/
def runList (E : List (Nat × Nat)) : List (Nat × Nat) :=
  (Id.run (cc (S := TestStream 3) ⟨E⟩)).1.toList

/-- `cc` gives the same forest on the proof model as on the list instance. -/
def sameAsList (E : List (Nat × Nat)) : Bool :=
  (runModel E).1 == some (runList E)

-- Base case (2 ≤ M = 3 edges): `load` 2 + `store` 2 arcs, one record per block.
#guard runModel [(1, 2), (2, 3)] == (some [(1, 2), (1, 3)], 2 + 2)

-- Recursion (more than 3 edges), with at most 4 vertices so the forest fits in memory.
#guard sameAsList [(4, 5), (5, 6), (6, 7), (7, 4)]
#guard sameAsList [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
#guard sameAsList [(3, 4), (1, 2), (4, 3), (2, 1), (3, 4), (1, 2), (2, 1)]
#guard sameAsList [(2, 3), (3, 4), (1, 4), (2, 3), (1, 2), (4, 1), (3, 1), (2, 4)]

/-! ## Lawfulness -/

example (P : Machine) (C : Costs) : LawfulExtMem (TimeM ℕ) (ModelStream P C) :=
  inferInstance

-- Only Lean's standard axioms; in particular no `sorryAx`.
/-- info: 'ExtCC.instLawfulModelStream' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms instLawfulModelStream

/-! ## The cost lemmas are usable

`simp` with the cost lemmas (`ModelStream.time_*`, `length_ret_*`) and CSLib's
`time_bind` computes the exact cost of generic algorithm code on the proof model, for
any machine and costs. These are the shapes the I/O proofs will need. -/

-- `relabel`: sort F by child, sort I, join, sort I by first component, join.
example (P : Machine) (C : Costs) (F I : ModelStream P C (Nat × Nat)) :
    (relabel F I).time =
      C.sortBy (ExtMem.length F) (ExtMem.length F) +
        (C.sortBy (ExtMem.length I) (ExtMem.length I) +
          (C.mergeJoin (ExtMem.length I) (ExtMem.length F) (ExtMem.length I) +
            (C.sortBy (ExtMem.length I) (ExtMem.length I) +
              C.mergeJoin (ExtMem.length I) (ExtMem.length F) (ExtMem.length I)))) := by
  simp [relabel]

-- `contract`: `relabel`, then a `filterMap` dropping loops. Needs `relabel`'s size fact
-- (its output has |E| edges), which `simp` can't find on its own.
example (P : Machine) (C : Costs) (F E : ModelStream P C (Nat × Nat)) :
    (contract F E).time = (relabel F E).time +
      C.filterMap (ExtMem.length E) (ExtMem.length (contract F E).ret.1) := by
  simp [contract, (relabel F E).ret.2]

-- `filterMap` drops records, so its output is no longer than its input; the bound on
-- `contract`'s output follows.
example (P : Machine) (C : Costs) (F E : ModelStream P C (Nat × Nat)) :
    ExtMem.length (ExtMem.filterMap dropLoop (relabel F E).ret.1).ret.1 ≤ ExtMem.length E :=
  (ModelStream.length_ret_filterMap_le _ _).trans_eq (relabel F E).ret.2

-- The base case: `load`, then `store` the forest. Its cost is the `load` field on |E| plus
-- the `store` field on the forest's size, which is at most 2|E| because the loaded list
-- has exactly |E| edges (`length_ret_load`).
example (P : Machine) (C : Costs) (E : ModelStream P C (Nat × Nat))
    (h : ExtMem.length E ≤ ExtMem.memSize (ModelStream P C)) :
    (baseCase E h).time =
      C.load (ExtMem.length E) + C.store (baseForest (ExtMem.load E h).ret.1).length ∧
    (baseForest (ExtMem.load E h).ret.1).length ≤ 2 * ExtMem.length E :=
  ⟨by simp [baseCase], by simpa using length_baseForest_le (ExtMem.load E h).ret.1⟩
