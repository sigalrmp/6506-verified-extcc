module

import ExtCC.Contract
meta import ExtCC.Contract
import ExtCCTest.ListInstance

/-!
# Tests: `contract` on hand-built inputs

Runs the generic `contract` on the list-backed test instance. Expected outputs are worked
out by hand: relabel each endpoint by its star root in `F` (arcs `(root, leaf)`), then drop
loops. Compared up to permutation, as for `relabel`.
-/

open ExtCC

/-- `G / F` restricted to `E₂`, on the test instance, as a list. -/
def runContract (F E₂ : List (Nat × Nat)) : List (Nat × Nat) :=
  (Id.run (contract (S := TestStream 1) ⟨F⟩ ⟨E₂⟩)).1.toList

-- Star rooted at 1 with leaves 2, 3. Edge (2, 3) lies inside the star and becomes the
-- loop (1, 1), which is dropped; (2, 4) leaves the star and becomes (1, 4).
#guard (runContract [(1, 2), (1, 3)] [(2, 3), (2, 4)]).isPerm [(1, 4)]

-- Two stars, {1, 2} and {5, 6}: an edge between their leaves joins the two roots.
#guard (runContract [(1, 2), (5, 6)] [(2, 6)]).isPerm [(1, 5)]

-- Parallel edges are kept: (2, 4) and (3, 4) both become (1, 4).
#guard (runContract [(1, 2), (1, 3)] [(2, 4), (3, 4)]).isPerm [(1, 4), (1, 4)]

-- An edge from a root to its own leaf becomes a loop and is dropped.
#guard (runContract [(1, 2)] [(1, 2), (2, 1)]).isPerm []

-- Empty forest: no edge changes, and loops already in E₂ are still dropped.
#guard (runContract [] [(3, 4), (5, 5)]).isPerm [(3, 4)]

-- Empty edge list.
#guard (runContract [(1, 2)] []).isPerm []
