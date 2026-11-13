module

/-!
# Test oracle: naive connected components

`naiveComponents` is deliberately simple and shares no code with the algorithm: it keeps
an explicit list of components (lists of vertices) and, for each edge, merges every
component that contains either endpoint. After processing a prefix of the edges, the
list is exactly the components of that prefix, so the final list is the components of
the graph.

`agreesWithOracle E F` checks a forest `F` against it: two vertices of `E` have the same
root in `F` exactly when they are in the same component, and `F` mentions no vertex that
is not an endpoint of `E`. It compares components, not which vertex is the root.

Random graphs come from `Workload.lean`.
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
