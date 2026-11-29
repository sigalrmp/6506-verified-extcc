module

import ExtCC.Device
meta import ExtCC.Device

/-!
# Tests: the device's merge-join

On sorted inputs with duplicate keys on both sides, empty inputs, no matches and all
matches, `mergeJoin` must give exactly the first-match law of `ExtCC/Laws.lean`
(`as.map fun a => f a (bs.find? fun b => keyB b == keyA a)`), a well-formed output,
reads at most its charge (it may stop reading `bs` early), writes exactly ⌈|as|/B⌉,
reads + writes + skipped blocks of `bs` exactly equal to the charge, release every buffer,
and peak at most 3B (a block of each input and the output block).
-/

open ExtCC

/-- M = 6, B = 2, k = 2, c = 2. -/
def j6 : Machine :=
  { M := 6, B := 2, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 9, B = 3, k = 2, c = 2. -/
def j9 : Machine :=
  { M := 9, B := 3, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 3, B = 1, k = 2, c = 2. -/
def j3 : Machine :=
  { M := 3, B := 1, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- `n` pseudo-random keys below `range`, sorted, each paired with its position. -/
def sortedKeys (seed n range : Nat) : List (Nat × Nat) :=
  let keys := (List.range n).map fun i => (seed * 7919 + i * i * 31 + i * 17) % range
  (keys.mergeSort (· ≤ ·)).zipIdx

/-- The first-match law for joining `as` with `bs` on the first components. -/
def joinLaw (as bs : List (Nat × Nat)) : List ((Nat × Nat) × Option (Nat × Nat)) :=
  as.map fun a => (a, bs.find? fun b => b.1 == a.1)

/-- All the checks above, for `mergeJoin Prod.fst Prod.fst Prod.mk` on `as` and `bs`. -/
def joinOk (P : Machine) (as bs : List (Nat × Nat)) : Bool :=
  match (do
      let ⟨s, _⟩ ← DevStream.ofList (P := P) as
      let ⟨t, _⟩ ← DevStream.ofList (P := P) bs
      let ⟨u, _⟩ ← DevStream.mergeJoin Prod.fst Prod.fst Prod.mk s t
      pure u).measure with
  | (.ok u, st) =>
    u.toList == joinLaw as bs && u.wellFormed && u.length == as.length &&
      st.reads ≤ P.scan as.length + P.scan bs.length && st.writes == P.scan as.length &&
      st.reads + st.writes + st.skips ==
        P.scan as.length + P.scan bs.length + P.scan as.length &&
      st.held == 0 && st.peak ≤ 3 * P.B
  | (.error _, _) => false

/-- `joinOk` on every pair of sizes below `bound`, for several key ranges and seeds. -/
def allJoinOk (P : Machine) (bound : Nat) : Bool :=
  (List.range bound).all fun na => (List.range bound).all fun nb =>
    [1, 3, 8].all fun range => [0, 1].all fun seed =>
      joinOk P (sortedKeys seed na range) (sortedKeys (seed + 5) nb range)

#guard allJoinOk j6 13
#guard allJoinOk j9 13
#guard allJoinOk j3 13

/-- Keys `0, step, 2·step, …` (n of them, each repeated `rep` times), tagged. -/
def spaced (n step offset rep : Nat) : List (Nat × Nat) :=
  ((List.range n).flatMap fun i => List.replicate rep (i * step + offset)).zipIdx

-- No matches: even keys against odd keys.
#guard joinOk j6 (spaced 6 2 0 2) (spaced 6 2 1 1)
#guard (joinLaw (spaced 6 2 0 2) (spaced 6 2 1 1)).all (·.2.isNone)
-- All matched, with duplicates on both sides: each `a` meets the first of its key's `b`s.
#guard joinOk j6 (spaced 5 1 0 3) (spaced 5 1 0 2)
#guard (joinLaw (spaced 5 1 0 3) (spaced 5 1 0 2)).all (·.2.isSome)
#guard joinOk j9 (spaced 7 1 0 2) (spaced 7 1 0 3)
-- Empty inputs.
#guard joinOk j6 [] (spaced 4 1 0 1) && joinOk j6 (spaced 4 1 0 1) [] && joinOk j6 [] []

-- With `as` empty, `bs` is not read at all.
#guard match (do
    let ⟨s, _⟩ ← DevStream.ofList (P := j6) ([] : List (Nat × Nat))
    let ⟨t, _⟩ ← DevStream.ofList (P := j6) (spaced 4 1 0 1)
    let ⟨u, _⟩ ← DevStream.mergeJoin Prod.fst Prod.fst Prod.mk s t
    pure u).measure with
  | (.ok _, st) => st.reads == 0 && st.writes == 0 && st.skips == 2
  | (.error _, _) => false

-- `bs` is read only as far as needed: every `a` key is below every `b` key, so only the
-- first block of `bs` is read.
#guard match (do
    let ⟨s, _⟩ ← DevStream.ofList (P := j6) (spaced 4 1 0 1)
    let ⟨t, _⟩ ← DevStream.ofList (P := j6) (spaced 8 1 100 1)
    let ⟨u, _⟩ ← DevStream.mergeJoin Prod.fst Prod.fst Prod.mk s t
    pure u).measure with
  | (.ok _, st) => st.reads == 2 + 1 && st.writes == 2 && st.skips == 4 - 1
  | (.error _, _) => false
