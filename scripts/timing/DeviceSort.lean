import ExtCC.Device
import Timing
import Workload

/-!
# Timing check: the device's external merge sort

Run with `lake build ExtCC Workload Timing`, then `lake env lean scripts/timing/DeviceSort.lean`.
Not part of `lake test`.

Sorts n pseudo-random records on a machine with M = 1024, B = 32, k = 8. The work is
O(n·k) per merge pass plus the in-memory run sorts, with a pass count that grows like
log_k(n/M), so doubling n should a little more than double the time. Much worse than
that would mean arrays are being copied. Times are from Lean's interpreter, measured
with `timeIt`.
-/

open ExtCC

/-- M = 1024, B = 32, k = 8, c = 2. -/
def bench : Machine :=
  { M := 1024, B := 32, k := 8, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- Time `sortBy` on `n` records and print the counts. -/
def timeSort (n : Nat) : IO Unit := do
  let l := randomRecords 0 n 1000000
  IO.println s!"n = {l.length}"
  let ((r, st), ms) ← timeIt s!"sort {n}" (large := true) fun _ => (do
    let ⟨s, _⟩ ← DevStream.ofList (P := bench) l
    let ⟨t, _⟩ ← DevStream.sortBy Prod.fst s
    pure t.length).measure
  let ok := match r with | .ok m => m == n | .error _ => false
  IO.println s!"  ok = {ok}, reads = {st.reads}, writes = {st.writes}, peak = {st.peak}, \
    {ms} ms"

#eval do
  for n in [12500, 25000, 50000, 100000] do timeSort n
