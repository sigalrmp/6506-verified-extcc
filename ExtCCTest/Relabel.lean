module

import ExtCC.Relabel
meta import ExtCC.Relabel
import ExtCCTest.ListInstance

/-!
# Tests: `relabel` on hand-built inputs

Runs the generic `relabel` on the list-backed test instance. RL is defined as a set
(Section 3), and `relabel`'s output order is an implementation detail, so outputs are
compared up to permutation (`isPerm`). Expected outputs are computed by hand from
RL(F, I) = {(r(u), r(v)) : (u, v) ∈ I}, where r(x) = p if (p, x) ∈ F, else x.
-/

open ExtCC

/-- `RL(F, I)` on the test instance, as a list. Forest arcs are `(parent, child)`. -/
def runRelabel (F I : List (Nat × Nat)) : List (Nat × Nat) :=
  (Id.run (relabel (S := TestStream 1) ⟨F⟩ ⟨I⟩)).1.toList

-- Star rooted at 1 with leaves 2, 3. Edge (2, 3) has both endpoints relabeled, (4, 2)
-- only its second, and (5, 6) neither.
#guard (runRelabel [(1, 3), (1, 2)] [(2, 3), (4, 2), (5, 6)]).isPerm [(1, 1), (4, 1), (5, 6)]

-- A root keeps its label: r(1) = 1 since 1 is nobody's child.
#guard (runRelabel [(1, 2)] [(1, 2)]).isPerm [(1, 1)]


-- Empty forest: every vertex is its own root, so nothing changes.
#guard (runRelabel [] [(2, 3), (4, 5)]).isPerm [(2, 3), (4, 5)]

-- Empty edge list.
#guard (runRelabel [(1, 2)] []).isPerm []

-- Step 5 of Algorithm CC: relabeling forest arcs (parent, child) by another forest is a
-- round of pointer jumping. Parent 7 becomes its own parent 10; children 3 and 4 have
-- no parent in F and stay. Orientation is preserved.
#guard (runRelabel [(10, 7)] [(7, 3), (7, 4)]).isPerm [(10, 3), (10, 4)]

-- First match: if F lists two parents for the same vertex (not a star forest, but
-- `mergeJoin` allows it), the first arc in F's order wins.
#guard (runRelabel [(1, 5), (2, 5)] [(5, 9)]).isPerm [(1, 9)]

#guard (runRelabel [(1, 2), (1, 3), (4, 5)] [(2, 5), (3, 6), (1, 7)]).isPerm [(1, 7), (1, 4), (1, 6)]

#guard (runRelabel [(3,1), (3,7), (3,9), (5,2), (5,8), (6,4)] [(1,8), (7,10), (2,4), (3,11), (9,1), (5,6), (12,13)]).isPerm [(3, 5), (5, 6), (3, 11), (5, 6), (3, 10), (3, 3), (12, 13)]
