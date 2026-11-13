module

import ExtCC.CC
meta import ExtCC.CC
import ExtCCTest.Forest
meta import ExtCCTest.Forest
import ExtCCTest.ListInstance
meta import ExtCCTest.ListInstance
import ExtCCTest.Oracle
meta import ExtCCTest.Oracle
import Workload
meta import Workload

/-!
# Tests: Algorithm CC on hand-built graphs

Runs the generic `cc` on the list-backed test instance with several memory sizes M. With
M = 1 every recursive call bottoms out at one edge, so the recursion (split, contract,
relabel, union) does all the work; a large M solves the whole graph in the base case.

Expected forests are worked out by hand. With this base case, every vertex's final root
is the smallest vertex of its component: the base case picks component minima, a G′
vertex is the minimum of its G₁ component, and so the minimum over a G′ component is
the minimum over the G component. (The specification only asks for some root per
component; the oracle tests compare components, not roots.) Compared up to permutation,
with the star-forest property and the size bound checked too.

The second half runs `cc` on pseudo-random graphs and compares it with the naive oracle
(`ExtCCTest/Oracle.lean`), which checks components rather than roots.
-/

open ExtCC

/-- `cc E` on the test instance with memory size `M`, as a list. -/
def runCC (M : Nat) [NeZero M] (E : List (Nat × Nat)) : List (Nat × Nat) :=
  (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList

/-- `cc E` with memory size `M`, checked against the expected arcs, the star-forest
property and the size bound. -/
def checkCC (M : Nat) [NeZero M] (E expected : List (Nat × Nat)) : Bool :=
  let F := runCC M E
  F.isPerm expected && isStarForest F && F.length ≤ 2 * E.length

/-- `checkCC` for M = 1, 2, 3 and 100. -/
def checkAllM (E expected : List (Nat × Nat)) : Bool :=
  checkCC 1 E expected && checkCC 2 E expected && checkCC 3 E expected &&
    checkCC 100 E expected

-- Path 1 - 2 - 3. With M = 1: F₁ = {(1, 2)}, G′ = {(1, 3)}, F′ = {(1, 3)}, and relabelling
-- F₁ by F′ leaves (1, 2) as it is.
#guard checkAllM [(1, 2), (2, 3)] [(1, 2), (1, 3)]

-- The minimum is not in E₁. With M = 1: F₁ = {(3, 4)}; G′ = {(3, 5), (1, 5)}, whose own
-- recursion gives F′ = {(1, 3), (1, 5)}; relabelling F₁'s (3, 4) by F′ gives (1, 4).
#guard checkAllM [(3, 4), (4, 5), (1, 5)] [(1, 3), (1, 4), (1, 5)]

-- Two components, interleaved in the edge list.
#guard checkAllM [(1, 2), (10, 11), (2, 3), (11, 12)] [(1, 2), (1, 3), (10, 11), (10, 12)]

-- Cycle 4 - 5 - 6 - 7 - 4.
#guard checkAllM [(4, 5), (5, 6), (6, 7), (7, 4)] [(4, 5), (4, 6), (4, 7)]

-- E₁'s edges all become loops in the paper's G / CC(G₁); here they are simply not in G′.
-- E₂ connects two E₁ stars.
#guard checkAllM [(1, 2), (3, 4), (2, 4), (2, 3)] [(1, 2), (1, 3), (1, 4)]

-- Parallel edges and a loop.
#guard checkAllM [(5, 6), (6, 5), (6, 6), (5, 6)] [(5, 6)]

-- A single loop: no arcs.
#guard checkAllM [(7, 7)] []

-- No edges.
#guard checkAllM [] []

-- A star given leaf-first, root 0.
#guard checkAllM [(3, 0), (2, 0), (1, 0), (4, 0)] [(0, 1), (0, 2), (0, 3), (0, 4)]

-- A 9-edge path in worst-case order for the base case, so several levels of recursion.
#guard checkAllM [(10, 9), (9, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (3, 2), (2, 1)]
  [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10)]

/-! ## Random graphs against the naive oracle -/

/-- `cc E` with memory size `M` is a star forest within the size bound and has the same
components as the naive oracle. -/
def checkOracle (M : Nat) [NeZero M] (E : List (Nat × Nat)) : Bool :=
  let F := runCC M E
  isStarForest F && agreesWithOracle E F && F.length ≤ 2 * E.length

/-- `checkOracle` for M = 1, 2, 3 and 8. -/
def checkOracleAllM (E : List (Nat × Nat)) : Bool :=
  checkOracle 1 E && checkOracle 2 E && checkOracle 3 E && checkOracle 8 E

-- 300 small graphs: 2 to 16 vertices, 0 to 39 edges, so from many components (sparse)
-- to one (dense), with loops and parallel edges.
#guard (List.range 300).all fun seed => checkOracleAllM (randomGraph seed (2 + seed % 15) (seed % 40))

-- 100 graphs with large, spread-out vertex labels (multiples of 1000, offset by 7).
#guard (List.range 100).all fun seed =>
  checkOracleAllM (randomGraph (1000 + seed) (2 + seed % 15) (seed % 40) 1000 7)

-- A few larger graphs: 200 vertices and 300 edges (several components, deep recursion
-- with M = 1).
#guard (List.range 5).all fun seed =>
  let E := randomGraph (5000 + seed) 200 300
  checkOracle 1 E && checkOracle 16 E
