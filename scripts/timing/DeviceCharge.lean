import ExtCC.CC
import ExtCC.Device
import ExtCC.Device.Instance
import ExtCC.Stream
import Workload

/-!
# Device transfers against the proof model's charge

Run with `lake build ExtCC Workload`, then
`lake env lean scripts/timing/DeviceCharge.lean`. Not part of `lake test` (which checks the
transfers against the proof model with device cost tables, in `ExtCCTest/DeviceCC.lean`).

Runs `cc` on the device and on the proof model with `exactCosts`, on `randomGraphSuite 30`
(the graphs of `ExtCCTest/DeviceCC.lean`) and three 300-edge graphs, and prints, per
machine, the total device transfers (reads + writes), the total charge `(cc E).time`,
their ratio overall, the smallest and largest per-graph ratio, and the largest peak.
-/

open ExtCC Cslib.Algorithms.Lean

/-- A machine from its parameters. -/
def mk (M B k c : Nat) (h1 : 0 < B) (h2 : 2 ≤ k) (h3 : 2 ≤ c) (h4 : B ∣ M)
    (h5 : (k + 1) * B ≤ M) : Machine :=
  { M := M, B := B, k := k, c := c,
    B_pos := h1, two_le_k := h2, two_le_c := h3, B_dvd_M := h4, merge_fits := h5 }

def c3 := mk 3 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
def c6 := mk 6 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
def c8 := mk 8 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
def c9 := mk 9 3 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The device's counts for `cc E`. -/
def runDevice (P : Machine) (E : List (Nat × Nat)) : DevStats :=
  (do
    let ⟨s, _⟩ ← DevStream.ofList (P := P) E
    let ⟨F, _⟩ ← cc s
    pure F.length).measure.2

/-- The proof model's charge for `cc E` with `exactCosts` (without the initial `store`). -/
def modelTime (P : Machine) (E : List (Nat × Nat)) : Nat :=
  (cc (ExtMem.store (S := ModelStream P (exactCosts P)) E).ret.1).time

/-- Print the totals and ratios for machine `P` on the graphs `Es`. -/
def report (name : String) (P : Machine) (Es : List (List (Nat × Nat))) : IO Unit := do
  let mut lo := 1000.0
  let mut hi := 0.0
  let mut sumD := 0
  let mut sumM := 0
  let mut maxPeak := 0
  for E in Es do
    let st := runDevice P E
    let d := st.reads + st.writes
    let m := modelTime P E
    sumD := sumD + d
    sumM := sumM + m
    maxPeak := max maxPeak st.peak
    if m > 0 then
      let r := d.toFloat / m.toFloat
      lo := min lo r
      hi := max hi r
  IO.println s!"{name}: graphs = {Es.length}, device = {sumD}, charge = {sumM}, \
    ratio = {sumD.toFloat / sumM.toFloat} (min {lo}, max {hi}), peak = {maxPeak}"

#eval do
  report "M=3 B=1 k=2 c=2" c3 (randomGraphSuite 30)
  report "M=6 B=2 k=2 c=2" c6 (randomGraphSuite 30)
  report "M=8 B=2 k=3 c=2" c8 (randomGraphSuite 30)
  report "M=9 B=3 k=2 c=3" c9 (randomGraphSuite 30)
  report "M=3, 300 edges" c3 ([0, 1, 2].map fun s => randomGraph s 100 300)
  report "M=9, 300 edges" c9 ([0, 1, 2].map fun s => randomGraph s 60 300)
