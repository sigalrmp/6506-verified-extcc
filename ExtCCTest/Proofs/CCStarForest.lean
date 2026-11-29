module

import ExtCC.Proofs.CCStarForest
meta import ExtCC.Proofs.CCStarForest
import ExtCCTest.SmallCases
meta import ExtCCTest.SmallCases
import ExtCC.Stream
import Workload
meta import Workload

/-!
# Tests: the star-forest theorem and its recursive step

Axioms pinned; `step_inv_stream` specializes to the list instance and to the proof model.
On the list instance, checked exhaustively on small inputs: for every star forest F₁, every
E₂ of at most one edge, and every star forest F′ on the vertices of G′ = `contract F₁ E₂`,
step 5's output is a star forest on the vertices of F₁ ++ E₂ (taking E₁ = F₁). Without
the hypothesis that F′'s vertices are vertices of G′, the output can fail to be a star
forest.

`cc_starForest`: axioms pinned; it specializes to the list instance and the proof model;
both parts checked by running `cc` on `randomGraphSuite 30` (90 graphs) with M = 1, 2, 3, 8
on the list instance.
-/

open ExtCC

/-- info: 'ExtCC.step_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_inv

/-- info: 'ExtCC.step_inv_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_inv_stream

-- `step_inv_stream` specializes to the list test instance ...
example (E₁ E₂ F₁ F' : List (Nat × Nat)) (h₁ : IsStarForest F₁)
    (h₁e : endpoints F₁ ⊆ endpoints E₁) (h' : IsStarForest F')
    (h'e : endpoints F' ⊆
      endpoints (Id.run (contract (S := TestStream 1) ⟨F₁⟩ ⟨E₂⟩)).1.toList) :
    IsStarForest (Id.run (ExtMem.append (S := TestStream 1) ⟨F'⟩
        (Id.run (relabel (S := TestStream 1) ⟨F'⟩ ⟨F₁⟩)).1)).1.toList :=
  (step_inv_stream (S := TestStream 1) ⟨E₁⟩ ⟨E₂⟩ ⟨F₁⟩ ⟨F'⟩ h₁ h₁e h' h'e).1

-- ... and to the proof model, on any machine and costs.
example (P : Machine) (C : Costs) (E₁ E₂ F₁ F' : ModelStream P C (Nat × Nat))
    (h₁ : IsStarForest F₁.contents) (h₁e : endpoints F₁.contents ⊆ endpoints E₁.contents)
    (h' : IsStarForest F'.contents)
    (h'e : endpoints F'.contents ⊆ endpoints (contract F₁ E₂).ret.1.contents) :
    endpoints (ExtMem.append F' (relabel F' F₁).ret.1).ret.1.contents ⊆
      endpoints (E₁.contents ++ E₂.contents) :=
  (step_inv_stream E₁ E₂ F₁ F' h₁ h₁e h' h'e).2

/-- Step 5 on the list instance: `append F′ (relabel F′ F₁)`. -/
def runStep5 (F' F₁ : List (Nat × Nat)) : List (Nat × Nat) :=
  (Id.run (ExtMem.append (S := TestStream 1) ⟨F'⟩
    (Id.run (relabel (S := TestStream 1) ⟨F'⟩ ⟨F₁⟩)).1)).1.toList

/-- Edge lists of at most one edge over {0, 1, 2, 3} (17). -/
def edgeLists1 : List (List (Nat × Nat)) := arcLists4.filter (·.length ≤ 1)

#guard edgeLists1.length = 17

-- The step lemma's conclusion, on every F₁, E₂ and admissible F′ above (E₁ = F₁).
#guard starForests4.all fun F₁ => edgeLists1.all fun E₂ =>
  let G := runContract F₁ E₂
  (starForests4.filter fun F' => subVertices F' G).all fun F' =>
    decide (IsStarForest (runStep5 F' F₁)) && subVertices (runStep5 F' F₁) (F₁ ++ E₂)

-- The admissible F′ are not only the empty forest: some (F₁, E₂) admit a nonempty F′.
#guard starForests4.any fun F₁ => edgeLists1.any fun E₂ =>
  starForests4.any fun F' => !F'.isEmpty && subVertices F' (runContract F₁ E₂)

-- Without "F′'s vertices are vertices of G′": F₁ = 1 → 2, E₂ empty (so G′ is empty), and
-- F′ = 2 → 3 uses the leaf 2. The output (2, 3), (1, 2) has 2 as parent and child.
#guard runContract [(1, 2)] [] = []
#guard runStep5 [(2, 3)] [(1, 2)] = [(2, 3), (1, 2)]
#guard !decide (IsStarForest (runStep5 [(2, 3)] [(1, 2)]))

/-! ## The theorem for `cc` -/

/-- info: 'ExtCC.cc_starForest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cc_starForest

/-- info: 'ExtCC.contents_cc_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contents_cc_step

-- `cc_starForest` specializes to the list test instance ...
example (M : Nat) [NeZero M] (E : List (Nat × Nat)) :
    IsStarForest (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList ∧
      endpoints (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList ⊆ endpoints E :=
  cc_starForest (S := TestStream M) ⟨E⟩

-- ... and to the proof model, on any machine and costs.
example (P : Machine) (C : Costs) (E : ModelStream P C (Nat × Nat)) :
    IsStarForest (cc E).ret.1.contents ∧ endpoints (cc E).ret.1.contents ⊆ endpoints E.contents :=
  cc_starForest E

/-- `cc E` on the list instance with memory size `M`. -/
def runCC (M : Nat) [NeZero M] (E : List (Nat × Nat)) : List (Nat × Nat) :=
  (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList

/-- Both parts of the theorem, decided on one run. -/
def ccInvHolds (M : Nat) [NeZero M] (E : List (Nat × Nat)) : Bool :=
  decide (IsStarForest (runCC M E)) && subVertices (runCC M E) E

#guard (randomGraphSuite 30).length = 90
#guard (randomGraphSuite 30).all (ccInvHolds 1)
#guard (randomGraphSuite 30).all (ccInvHolds 2)
#guard (randomGraphSuite 30).all (ccInvHolds 3)
#guard (randomGraphSuite 30).all (ccInvHolds 8)
