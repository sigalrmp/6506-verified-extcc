module

/-!
# Workloads: reproducible pseudo-random inputs

Inputs for tests and timing scripts, kept out of the algorithm library and the test
library so both can use them. All come from one linear congruential generator (`lcg`):
`randomGraph` (edge lists, with loops and parallel edges allowed), `randomGraphSuite`
(a fixed family of small random graphs) and `randomRecords` (records to sort).
-/

public section

/-- One step of a 64-bit linear congruential generator. -/
def lcg (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `m` pseudo-random edges on vertices `{0, …, n-1}`, scaled by `scale` and shifted by
`offset` (so vertex labels need not be small or contiguous), from seed `seed`.
Tail-recursive (edges are collected in reverse, then reversed), so the stack does not
grow with `m`. -/
def randomGraph (seed n m : Nat) (scale : Nat := 1) (offset : Nat := 0) :
    List (Nat × Nat) :=
  let rec go (s : Nat) (acc : List (Nat × Nat)) : Nat → List (Nat × Nat)
    | 0 => acc.reverse
    | k + 1 =>
      let s₁ := lcg s
      let s₂ := lcg s₁
      go s₂ (((s₁ / 2 ^ 33) % n * scale + offset, (s₂ / 2 ^ 33) % n * scale + offset) :: acc) k
  go (lcg (seed + 1)) [] m

/-- Small random graphs: for each seed below `seeds`, one graph on 5, one on 12 and one on
40 vertices, with up to 8, 29 and 40 edges. -/
def randomGraphSuite (seeds : Nat) : List (List (Nat × Nat)) :=
  (List.range seeds).flatMap fun seed =>
    [randomGraph seed 5 (seed % 9), randomGraph seed 12 (seed % 25 + 5),
      randomGraph seed 40 (seed % 33 + 8)]

/-- `n` records `(key, i)` with pseudo-random keys below `range`, from seed `seed`. -/
def randomRecords (seed n range : Nat) : List (Nat × Nat) := Id.run do
  let mut s := lcg (seed + 1)
  let mut out := Array.mkEmpty n
  for i in [0:n] do
    out := out.push ((s / 2 ^ 33) % range, i)
    s := lcg s
  pure out.toList

end
