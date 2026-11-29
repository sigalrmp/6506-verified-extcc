module

public import ExtCC.Contract
public import ExtCC.Proofs.StarForest
public import ExtCCTest.ListInstance
meta import ExtCC.Contract
meta import ExtCC.Proofs.StarForest
meta import ExtCCTest.ListInstance

/-!
# Small exhaustive cases

Inputs and helpers shared by the exhaustive checks in the proof tests: every list of at
most two arcs over the vertices {0, 1, 2, 3}, the star forests among them, and `contract`
run on the list instance.
-/

public section

open ExtCC

/-- Every list of at most two arcs over the vertices {0, 1, 2, 3} (273 lists). -/
def arcLists4 : List (List (Nat × Nat)) :=
  let arcs := (List.range 4).flatMap fun p => (List.range 4).map fun c => (p, c)
  let l1 := arcs.map ([·])
  [] :: l1 ++ l1.flatMap fun F => arcs.map (· :: F)

/-- The star forests among `arcLists4` (61). -/
def starForests4 : List (List (Nat × Nat)) := arcLists4.filter fun F => decide (IsStarForest F)

/-- `contract F E₂` on the list instance, as a list. -/
def runContract (F E₂ : List (Nat × Nat)) : List (Nat × Nat) :=
  (Id.run (contract (S := TestStream 1) ⟨F⟩ ⟨E₂⟩)).1.toList

/-- `A`'s vertices are among `B`'s. -/
def subVertices (A B : List (Nat × Nat)) : Bool :=
  (endpoints A).all fun w => (endpoints B).contains w

#guard arcLists4.length = 273

-- 1 empty + 12 single arcs + 12 ordered child pairs × 2 × 2 parents (not a child).
#guard starForests4.length = 61

#guard subVertices [(1, 2)] [(2, 1), (3, 3)]
#guard !subVertices [(1, 4)] [(2, 1)]
