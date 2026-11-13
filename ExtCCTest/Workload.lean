module

import Workload
meta import Workload

/-!
# Tests: the workload generators
-/

-- The generator is reproducible and gives the requested number of edges.
#guard randomGraph 7 10 20 == randomGraph 7 10 20
#guard (randomGraph 7 10 20).length == 20
#guard randomGraph 7 10 20 != randomGraph 8 10 20

/-- The generator with plain (non-tail) recursion, consing each edge onto the rest:
`randomGraph` must give the same edges in the same order. -/
def randomGraphRef (seed n m : Nat) (scale : Nat := 1) (offset : Nat := 0) :
    List (Nat × Nat) :=
  let rec go (s : Nat) : Nat → List (Nat × Nat)
    | 0 => []
    | k + 1 =>
      let s₁ := lcg s
      let s₂ := lcg s₁
      ((s₁ / 2 ^ 33) % n * scale + offset, (s₂ / 2 ^ 33) % n * scale + offset) :: go s₂ k
  go (lcg (seed + 1)) m

-- Same edges, in the same order, as the reference (with and without scale and offset).
#guard (List.range 40).all fun seed => (List.range 30).all fun m =>
  randomGraph seed (1 + seed % 13) m == randomGraphRef seed (1 + seed % 13) m &&
    randomGraph seed (1 + seed % 13) m 1000 7 == randomGraphRef seed (1 + seed % 13) m 1000 7
#guard randomGraph 3 50 2000 == randomGraphRef 3 50 2000

-- The suite has three graphs per seed, the third of 8 + (seed % 33) edges on 40 vertices.
#guard (randomGraphSuite 4).length == 12
#guard (randomGraphSuite 4)[11]! == randomGraph 3 40 11

-- Records: reproducible, the requested count, indices in order, keys below the range.
#guard randomRecords 5 100 10 == randomRecords 5 100 10
#guard (randomRecords 5 100 10).map (·.2) == List.range 100
#guard (randomRecords 5 100 10).all (·.1 < 10)
#guard randomRecords 5 100 1000 != randomRecords 6 100 1000
