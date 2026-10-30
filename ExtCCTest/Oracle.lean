module

/-!
# Test oracle: naive connected components, and random graphs

`naiveComponents` is deliberately simple and shares no code with the algorithm: it keeps
an explicit list of components (lists of vertices) and, for each edge, merges every
component that contains either endpoint. After processing a prefix of the edges, the
list is exactly the components of that prefix, so the final list is the components of
the graph.

`agreesWithOracle E F` checks a forest `F` against it: two vertices of `E` have the same
root in `F` exactly when they are in the same component, and `F` mentions no vertex that
is not an endpoint of `E`. It compares components, not which vertex is the root.

`randomGraph` gives reproducible pseudo-random edge lists (a linear congruential
generator), with loops and parallel edges allowed.
-/

public section

/-- The connected components of `E`, as lists of vertices. Isolated vertices are not
represented (only endpoints of edges appear). -/
def naiveComponents (E : List (Nat × Nat)) : List (List Nat) :=
  E.foldl (fun comps e =>
    let touching := comps.filter fun c => c.contains e.1 || c.contains e.2
    let others := comps.filter fun c => !(c.contains e.1 || c.contains e.2)
    (e.1 :: e.2 :: touching.flatten).eraseDups :: others) []

/-- Root of `v` in the forest `F` (arcs `(parent, child)`): its parent if it has one,
otherwise `v` itself. For a star forest this is the root of `v`'s star. -/
def rootOf (F : List (Nat × Nat)) (v : Nat) : Nat :=
  match F.find? (·.2 == v) with
  | some (p, _) => p
  | none => v

/-- The distinct endpoints of `E` (written independently of `ExtCC.vertices`). -/
def endpointsOf (E : List (Nat × Nat)) : List Nat :=
  (E.flatMap fun e => [e.1, e.2]).eraseDups

/-- `F` describes the components of `E`: same root ↔ same component, for every pair of
vertices, and every vertex of `F` is a vertex of `E`. -/
def agreesWithOracle (E F : List (Nat × Nat)) : Bool :=
  let V := endpointsOf E
  let comps := naiveComponents E
  let sameComp (u v : Nat) := comps.any fun c => c.contains u && c.contains v
  (V.all fun u => V.all fun v => sameComp u v == (rootOf F u == rootOf F v)) &&
    F.all fun a => V.contains a.1 && V.contains a.2

/-- One step of a 64-bit linear congruential generator. -/
def lcg (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `m` pseudo-random edges on vertices `{0, …, n-1}`, scaled by `scale` and shifted by
`offset` (so vertex labels need not be small or contiguous), from seed `seed`. -/
def randomGraph (seed n m : Nat) (scale : Nat := 1) (offset : Nat := 0) :
    List (Nat × Nat) :=
  let rec go (s : Nat) : Nat → List (Nat × Nat)
    | 0 => []
    | k + 1 =>
      let s₁ := lcg s
      let s₂ := lcg s₁
      ((s₁ / 2 ^ 33) % n * scale + offset, (s₂ / 2 ^ 33) % n * scale + offset) :: go s₂ k
  go (lcg (seed + 1)) m

/-! ## Checks on the oracle itself -/

-- Two components; a loop is its own component; parallel edges change nothing.
#guard (naiveComponents [(1, 2), (3, 4), (2, 1), (5, 5)]).length == 3

-- An edge joining two existing components merges them.
#guard (naiveComponents [(1, 2), (3, 4), (2, 3)]).length == 1

-- The correct star forest agrees; a forest that splits a component, merges two, or
-- invents a vertex does not.
#guard agreesWithOracle [(1, 2), (2, 3), (4, 5)] [(1, 2), (1, 3), (4, 5)]
#guard !agreesWithOracle [(1, 2), (2, 3), (4, 5)] [(1, 2), (4, 5)]
#guard !agreesWithOracle [(1, 2), (2, 3), (4, 5)] [(1, 2), (1, 3), (1, 4), (1, 5)]
#guard !agreesWithOracle [(1, 2)] [(1, 2), (1, 9)]

-- The generator is reproducible and gives the requested number of edges.
#guard randomGraph 7 10 20 == randomGraph 7 10 20
#guard (randomGraph 7 10 20).length == 20
#guard randomGraph 7 10 20 != randomGraph 8 10 20
