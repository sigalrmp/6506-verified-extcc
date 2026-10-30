module

/-!
# Test helpers for forests

Executable checks on forests given as lists of arcs `(parent, child)`, shared by the tests
of the base case and of Algorithm CC.
-/

public section

/-- Executable star-forest check, the two-part definition: (a) every vertex is a child at
most once; (b) no parent is also a child (so depth ≤ 1, and no `(v, v)` arcs). -/
def isStarForest (F : List (Nat × Nat)) : Bool :=
  let children := F.map Prod.snd
  children.Nodup && F.all fun a => !children.contains a.1

-- `isStarForest` itself rejects depth 2, two parents, and a self-arc.
#guard !isStarForest [(1, 2), (2, 3)]
#guard !isStarForest [(1, 3), (2, 3)]
#guard !isStarForest [(4, 4)]
#guard isStarForest [(1, 2), (1, 3), (5, 6)]
