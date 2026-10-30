module

import ExtCC.BaseCase
meta import ExtCC.BaseCase
import ExtCCTest.Forest
meta import ExtCCTest.Forest
import ExtCCTest.ListInstance

/-!
# Tests: the base case on hand-built graphs

Expected forests are worked out by hand: every vertex's root is the smallest vertex of its
component, and the output has an arc `(root, v)` for every non-root `v`. Compared up to
permutation. Each test also checks the output is a star forest (`isStarForest`, from
`ExtCCTest/Forest.lean`) and within the size bound.
-/

open ExtCC

/-- `baseForest E`, checked against the expected arcs, the star-forest property and the
size bound. -/
def checkBase (E expected : List (Nat × Nat)) : Bool :=
  let F := baseForest E
  F.isPerm expected && isStarForest F && F.length ≤ 2 * E.length

-- Path 1 - 2 - 3: one star rooted at 1.
#guard checkBase [(1, 2), (2, 3)] [(1, 2), (1, 3)]

-- Two components, edges given with the larger endpoint first.
#guard checkBase [(4, 3), (2, 1)] [(3, 4), (1, 2)]

-- Path 10 - 9 - ... - 1: the minimum is at distance 9 = |V| - 1 from vertex 10.
#guard checkBase [(10, 9), (9, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (3, 2), (2, 1)]
  [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10)]

-- A 501-vertex path listed from the far end, so the minimum (vertex 1) is processed last
-- in every pass and moves one hop per pass: about 500 passes before the fixpoint.
#guard checkBase ((List.range 500).reverse.map fun i => (i + 2, i + 1))
  ((List.range 500).map fun i => (1, i + 2))

-- The same path in the favourable order converges in one pass (plus one to confirm).
#guard checkBase ((List.range 500).map fun i => (i + 1, i + 2))
  ((List.range 500).map fun i => (1, i + 2))

-- Cycle 2 - 3 - 4 - 2.
#guard checkBase [(2, 3), (3, 4), (4, 2)] [(2, 3), (2, 4)]

-- Parallel edges: one arc, not two.
#guard checkBase [(5, 6), (6, 5)] [(5, 6)]

-- A loop on its own: vertex 7 is its own root, so no arc (and in particular no (7, 7)).
#guard checkBase [(7, 7)] []

-- A loop attached to a component changes nothing.
#guard checkBase [(1, 2), (2, 2)] [(1, 2)]

-- Root 0 (the smallest `Nat`) in the middle of a star.
#guard checkBase [(3, 0), (0, 5)] [(0, 3), (0, 5)]

-- No edges.
#guard checkBase [] []

/-- The generic wrapper on the list instance, with M = 3 and |E| = 3. -/
def runBaseCase : List (Nat × Nat) :=
  (Id.run (baseCase (S := TestStream 3) ⟨[(2, 3), (3, 4), (4, 2)]⟩ (by decide))).1.toList

-- It agrees with `baseForest`.
#guard runBaseCase == baseForest [(2, 3), (3, 4), (4, 2)]
