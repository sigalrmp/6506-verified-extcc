module

import Bench
meta import Bench
import ExtCC.CC
meta import ExtCC.CC
import ExtCC.Device.Instance
meta import ExtCC.Device.Instance
import ExtCCTest.Oracle
meta import ExtCCTest.Oracle
import ExtCCTest.Forest
meta import ExtCCTest.Forest

/-!
# Tests: the benchmark harness

The per-run logic (`Bench.measure`, interpreted, untimed) on tiny graphs:
* runs succeed and the sanity relations hold;
* |E| is as predicted, and the arc count is one per non-root vertex (a count only);
* `cc` on the device, on the same graphs and on one ~300-edge graph per family, returns a
  star forest whose stars are exactly the oracle's components (`agreesWithOracle`);
* the charge is left out above the limit; an invalid machine gives an error row;
* CSV rows have the header's field count, also when a device error's `repr` (which
  contains commas) is the status.

Also: machine validation, the sanity field, argument parsing, and the sweeps' sizes.
-/

open Bench ExtCC

-- Machine validation: each of `Machine`'s constraints is enforced.
#guard (machine? 16 4 3 2).isSome
#guard (machine? 16 4 4 2).isNone -- (k + 1)·B > M
#guard (machine? 15 4 2 2).isNone -- B ∤ M
#guard (machine? 16 4 1 2).isNone -- k < 2
#guard (machine? 16 4 3 1).isNone -- c < 2
#guard (machine? 16 0 3 2).isNone -- B = 0

/-- Tiny runs: five graphs (one with no edges) × three machines (two fan-ins on one). -/
def smokeSpecs : List Spec :=
  [Family.gnm 40 100, .grid 6 6, .cubes 2 4 4 1, .path 50, .path 1].flatMap fun f =>
    [(16, 4, 3), (64, 16, 3), (64, 16, 2)].map fun (M, B, k) =>
      { family := f, seed := 1, M := M, B := B, k := k }

/-- The rows of the tiny runs. -/
def smokeRows : List Row := smokeSpecs.map (measure defaultChargeLimit)

#guard smokeRows.length == 15
#guard smokeRows.all fun r => r.status == "ok" && r.sanity == "ok" && r.charge.isSome

-- With c = 2, transfers plus skipped merge-join blocks equal the charge on every smoke run,
-- and the device does skip blocks on some of them.
#guard smokeRows.all fun r => r.spec.c == 2 && r.charge == some (r.reads + r.writes + r.skips)
#guard smokeRows.any fun r => r.skips > 0

-- |E| as predicted, and one arc per vertex that is not its component's root (a count;
-- that the stars are the components is checked on the forest itself, below).
#guard smokeRows.all fun r =>
  let E := generate r.spec.family r.spec.seed r.spec.permute
  r.edges == r.spec.family.numEdges &&
    r.arcs == ((naiveComponents E).map fun C => C.length - 1).sum

-- `closedD` is at least 1 exactly when |E| > M, i.e. when `cc` recurses; on M = 16 some
-- graphs exceed 2M, so the recursion goes at least two levels there.
#guard smokeRows.all fun r => (r.closedD ≥ 1) == (r.edges > r.spec.M)
#guard smokeRows.any fun r => r.closedD ≥ 2

/-- `cc E` on the device: the forest, or `none` on a device error. -/
def deviceForest (P : Machine) (E : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  match (do
      let ⟨s, _⟩ ← DevStream.ofList (P := P) E
      let ⟨F, _⟩ ← cc s
      pure F.toList).measure with
  | (.ok F, _) => some F
  | (.error _, _) => none

/-- `cc` on the device for `s` gives a star forest whose stars are the components. -/
def componentsOk (s : Spec) : Bool :=
  match machine? s.M s.B s.k s.c with
  | none => false
  | some P =>
    let E := generate s.family s.seed s.permute
    match deviceForest P E with
    | some F => isStarForest F && agreesWithOracle E F
    | none => false

-- The smoke runs' forests are star forests with the oracle's components.
#guard smokeSpecs.all componentsOk

-- The component check can fail: the empty forest, or a star forest splitting the path
-- 0 – 1 – 2 – 3, is rejected.
#guard !agreesWithOracle (generate (.path 50) 1) []
#guard isStarForest [(0, 1), (2, 3)] && !agreesWithOracle (pathEdges 4).toList [(0, 1), (2, 3)]

-- One ~300-edge graph per family on M = 16, B = 4, k = 3 (several recursion levels).
#guard [Family.gnm 150 300, .grid 13 13, .cubes 4 5 5 1, .path 301].all fun f =>
  componentsOk { family := f, seed := 2, M := 16, B := 4, k := 3 }

-- Above the limit the charge is left out, and the sanity relations still hold.
#guard (smokeSpecs.map (measure 10)).all fun r =>
  (r.edges ≤ 10 || r.charge.isNone) && r.sanity == "ok"

-- An invalid machine gives an error row, not a crash.
#guard (measure 100
  { family := .path 5, seed := 0, M := 16, B := 4, k := 4 }).status ==
    "invalid machine"

-- CSV rows have the header's number of fields.
#guard smokeRows.all fun r => (r.toCsv.splitOn ",").length == (csvHeader.splitOn ",").length

-- Also when the status is a device error whose `repr` contains commas.
#guard (reprStr (DevError.malformed "x" 5 [2, 2, 1])).contains ','
#guard
  let e := reprStr (DevError.malformed "x" 5 [2, 2, 1])
  let s : Spec := { family := .path 5, seed := 0, M := 16, B := 4, k := 3 }
  let r : Row := { spec := s, status := "device error: " ++ e, sanity := "error" }
  (r.toCsv.splitOn ",").length == (csvHeader.splitOn ",").length
#guard csvField "a,b,,c" == "a;b;;c"

/-- info: "grid,w=6;h=6,true,1,60,16,4,3,2,2,35,278,236,514,2,16,516,1289,29520,90,15,0,0,ok,ok" -/
#guard_msgs in
#eval (measure defaultChargeLimit
  { family := .grid 6 6, seed := 1, M := 16, B := 4, k := 3 }).toCsv

-- The sanity field names every failed relation.
-- (Arguments: M, c, transfers, skips, peak, charge, ccBound, closed.)
#guard sanity 16 2 10 0 17 (some 9) 8 7 == "transfers>charge;transfers+skips≠charge;" ++
  "charge>ccBound;transfers>ccBound;ccBound>closed;peak>M"
#guard sanity 16 2 1 0 1 none 2 3 == "ok"
-- transfers + skips = charge is checked only with c = 2, and only with a charge.
#guard sanity 16 2 5 4 1 (some 9) 20 30 == "ok"
#guard sanity 16 2 5 3 1 (some 9) 20 30 == "transfers+skips≠charge"
#guard sanity 16 3 5 3 1 (some 9) 20 30 == "ok"

/-- The parsed command, if any. -/
def parsed? (args : List String) : Option Cmd :=
  match parseArgs args with
  | .ok c => some c
  | .error _ => none

#guard parsed? ["list"] == some .list
#guard parsed? ["sweep", "tiny"] == some (.sweep "tiny" false none defaultChargeLimit)
#guard parsed? ["sweep", "main", "--dry-run", "--out", "x.csv", "--charge-limit", "99"] ==
  some (.sweep "main" true (some "x.csv") 99)
#guard parsed? [] == none
#guard parsed? ["sweep"] == none
#guard parsed? ["sweep", "tiny", "--bogus"] == none
#guard parsed? ["sweep", "tiny", "--charge-limit", "lots"] == none

-- `isqrt` is ⌊√m⌋.
#guard (List.range 3000).all fun m => isqrt m * isqrt m ≤ m && m < (isqrt m + 1) * (isqrt m + 1)
#guard isqrt (2 ^ 40) == 2 ^ 20

-- Instances have at most m edges, and from m = 2¹⁰ on at least m/2 (at m = 2⁸ the cubes
-- are 16 layers of 2 × 2, 96 edges); G(n, m) instances draw at most half of all possible
-- edges.
#guard [2 ^ 8, 2 ^ 10, 2 ^ 12, 2 ^ 14, 2 ^ 16, 2 ^ 18].all fun m => allKinds.all fun kd =>
  let f := kd.instance m
  f.numEdges ≤ m && (m < 2 ^ 10 || 2 * f.numEdges ≥ m) &&
    match f with
    | .gnm n m => 4 * m ≤ n * (n - 1)
    | _ => true

-- The tiny sweep's graphs have exactly the predicted number of edges.
#guard ((sweeps.lookup "tiny").getD []).all fun s =>
  (generate s.family s.seed s.permute).length == s.family.numEdges

-- The sweeps' sizes, and every machine in them is valid. `tiny` has 26, not 2·2·7 = 28:
-- at m = 2⁸ the m/n = 10 and m/n = 20 instances are both G(34, 256) (n is raised to
-- 2⌊√m⌋ + 2), so that run appears once per machine.
#guard (sweeps.map fun (n, ss) => (n, ss.length)) ==
  [("tiny", 26), ("mem14", 7), ("mem16", 7), ("main", 656)]
#guard sweeps.all fun (_, ss) => ss.all fun s => (machine? s.M s.B s.k s.c).isSome

/-- info: "656 runs (384 with k = M/B − 1, 384 with k = 3), 328 with the exact charge (|E| ≤ 16384), total |E| = 56785088, largest |E| = 262144" -/
#guard_msgs in
#eval describe defaultChargeLimit ((sweeps.lookup "main").getD [])

/-- The `main` sweep's specs. -/
def mainSpecs : List Spec := (sweeps.lookup "main").getD []

/-- The graphs and machines of `main`, one spec each, with the textbook fan-in. -/
def mainTextbook : List Spec := specGrid mainMachines mainSizes [0, 1] allKinds

-- No spec appears twice in `main`.
#guard mainSpecs.eraseDups.length == mainSpecs.length

-- Every graph and machine appears with k = M/B − 1 and with k = 3, and nothing else does:
-- 384 graph-machine pairs, two runs each, less one for each of the 112 pairs whose textbook
-- k is 3 (M = 64, B = 16 and M = 1024, B = 256).
#guard mainTextbook.length == 384
#guard mainTextbook.all fun s => mainSpecs.contains s && mainSpecs.contains { s with k := 3 }
#guard mainSpecs.all fun s => (s.k == s.M / s.B - 1 || s.k == 3) &&
  mainTextbook.contains { s with k := s.M / s.B - 1 }
#guard (mainTextbook.filter fun s => s.k == 3).length == 112
#guard mainSpecs.length == 2 * 384 - 112

-- Runs for the same graph and machine are adjacent, textbook k first.
#guard ((mainSpecs.filter fun s => s.M == 256).take 2).map (·.k) == [15, 3]

#guard FanIn.k 1024 16 .textbook == 63 && FanIn.k 1024 16 (.fixed 3) == 3
