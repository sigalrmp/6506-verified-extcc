module

import ExtCC.CC
meta import ExtCC.CC
import ExtCC.Device
meta import ExtCC.Device
import ExtCC.Device.Instance
meta import ExtCC.Device.Instance
import ExtCC.Stream
meta import ExtCC.Stream
import ExtCCTest.ListInstance
meta import ExtCCTest.ListInstance
import Workload
meta import Workload

/-!
# Tests: Algorithm CC on the device

`cc` runs on the device through its `ExtMem` instance. On random graphs and several
machines:
* the forest is exactly the one the list test instance gives (both implement the same
  laws, so the outputs are equal as lists);
* the device's block transfers (reads + writes) are at most the proof model's charge
  `(cc E).time` with `exactCosts` on the same graph: the device stays within the charges
  on the whole algorithm;
* more precisely, the transfers lie between two runs of the proof model with cost tables
  that describe the device (`deviceUpper`, `deviceLower`): every device operation
  transfers exactly a scan of each stream it touches (a sort: one read and one write of
  every block per pass), except that `mergeJoin` may stop reading `bs` early. The two
  tables differ only there;
* every buffer is released and the peak stays within M.
-/

open ExtCC Cslib.Algorithms.Lean

/-- M = 3, B = 1, k = 2, c = 2: the smallest machine allowed. -/
def c3 : Machine :=
  { M := 3, B := 1, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 6, B = 2, k = 2, c = 2. -/
def c6 : Machine :=
  { M := 6, B := 2, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 8, B = 2, k = 3, c = 2. -/
def c8 : Machine :=
  { M := 8, B := 2, k := 3, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 9, B = 3, k = 2, c = 3. -/
def c9 : Machine :=
  { M := 9, B := 3, k := 2, c := 3,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- `cc E` on the device: the forest and the counts. -/
def runDevice (P : Machine) (E : List (Nat × Nat)) : Option (List (Nat × Nat)) × DevStats :=
  match (do
      let ⟨s, _⟩ ← DevStream.ofList (P := P) E
      let ⟨F, _⟩ ← cc s
      pure F.toList).measure with
  | (.ok F, st) => (some F, st)
  | (.error _, st) => (none, st)

/-- `cc E` on the list test instance with memory `M`. -/
def runList (M : Nat) [NeZero M] (E : List (Nat × Nat)) : List (Nat × Nat) :=
  (Id.run (cc (S := TestStream M) ⟨E⟩)).1.toList

/-- The proof model's cost for `cc E` with cost table `C` (without the initial `store`). -/
def modelTimeWith (P : Machine) (C : Costs) (E : List (Nat × Nat)) : Nat :=
  (cc (ExtMem.store (S := ModelStream P C) E).ret.1).time

/-- The proof model's charge for `cc E` with `exactCosts`. -/
def modelTime (P : Machine) (E : List (Nat × Nat)) : Nat := modelTimeWith P (exactCosts P) E

/-- What the device does: `exactCosts`, except that a sort reads and writes every block
once per pass (run formation plus one pass per merge level), whatever `c` is; and
`mergeJoin` reads all of `bs`, the most it can. -/
def deviceUpper (P : Machine) : Costs :=
  { exactCosts P with sortBy := fun i _ => 2 * P.scan i * (1 + Nat.clog P.k (i ⌈/⌉ P.M)) }

/-- As `deviceUpper`, but `mergeJoin` reads only `as` and, if both inputs are nonempty,
the first block of `bs`: the least it can. -/
def deviceLower (P : Machine) : Costs :=
  { deviceUpper P with
    mergeJoin := fun a b o => P.scan a + (if 0 < a ∧ 0 < b then 1 else 0) + P.scan o }

/-- One graph on machine `P`: whether all the checks above pass, and the proof model's
cost with `deviceLower`, the device's transfers, and the proof model's cost with
`deviceUpper`. Each computation runs once. With c = 2, `deviceUpper` must equal
`exactCosts` on the graph. The device's transfers plus the merge-join blocks it skipped
must equal `deviceUpper` exactly, and so equal the charge when c = 2. -/
def runOne (P : Machine) (M : Nat) [NeZero M] (E : List (Nat × Nat)) :
    Bool × Nat × Nat × Nat :=
  let (F, st) := runDevice P E
  let dev := st.reads + st.writes
  let charge := modelTime P E
  let lo := modelTimeWith P (deviceLower P) E
  let hi := modelTimeWith P (deviceUpper P) E
  let ok := P.M == M && F == some (runList M E) && dev ≤ charge && lo ≤ dev && dev ≤ hi &&
    (P.c != 2 || hi == charge) && st.held == 0 && st.peak ≤ P.M &&
    dev + st.skips == hi && (P.c != 2 || dev + st.skips == charge)
  (ok, lo, dev, hi)

/-- All the checks above for `E` on machine `P`, whose memory is `M`. -/
def deviceOk (P : Machine) (M : Nat) [NeZero M] (E : List (Nat × Nat)) : Bool :=
  (runOne P M E).1

/-- Every graph of `randomGraphSuite 30` passes `runOne` on `P`, and the totals of the three costs
(`deviceLower`, device, `deviceUpper`) are `totals`. -/
def suiteOk (P : Machine) (M : Nat) [NeZero M] (totals : Nat × Nat × Nat) : Bool :=
  let rs := (randomGraphSuite 30).map (runOne P M)
  rs.all (·.1) &&
    ((rs.map (·.2.1)).sum, (rs.map (·.2.2.1)).sum, (rs.map (·.2.2.2)).sum) == totals

-- Pinned totals (lower, device, upper). With c = 2 the upper table equals `exactCosts`
-- (checked per graph in `runOne`); with c = 3 (`c9`) the charge is 14028, so the gap to it
-- is the sort constant, not the device.
#guard suiteOk c3 3 (68295, 71245, 72197)
#guard suiteOk c6 6 (23820, 24910, 25200)
#guard suiteOk c8 8 (17542, 18486, 18710)
#guard suiteOk c9 9 (11019, 11543, 11665)
#guard ((randomGraphSuite 30).map (modelTime c9)).sum == 14028

-- Larger graphs (300 edges) on the smallest machine and on a larger block size.
#guard [0, 1, 2].all fun seed => deviceOk c3 3 (randomGraph seed 100 300)
#guard [0, 1, 2].all fun seed => deviceOk c9 9 (randomGraph seed 60 300)

-- The recursion runs: on 40 edges with M = 3 the device sorts and merges (reads exceed
-- a single scan by far), and the transfers are a large fraction of the charge.
#guard let (_, st) := runDevice c3 (randomGraph 7 40 40)
  st.reads > 100 && 2 * (st.reads + st.writes) ≥ modelTime c3 (randomGraph 7 40 40)

-- Not vacuous: the device does skip merge-join blocks, and over the suite on `c3` the
-- skips are exactly the gap between `deviceUpper` and the device in the pinned totals
-- (72197 − 71245).
#guard let (_, st) := runDevice c3 (randomGraph 7 40 40)
  st.skips > 0
#guard ((randomGraphSuite 30).map fun E => (runDevice c3 E).2.skips).sum == 72197 - 71245
