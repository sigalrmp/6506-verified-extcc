import ExtCC.CC
import ExtCC.Device
import ExtCC.Device.Instance
import Workload
import Timing

/-!
# Timing check: Algorithm CC on the device

Run with `lake build ExtCC Workload Timing`, then
`lake env lean scripts/timing/DeviceCC.lean`. Not part of `lake test`.

Times `cc` on the device for random graphs (|V| = |E|/2, `randomGraph`) of doubling size,
on a small machine (M = 64, B = 8, k = 4) and a larger one (M = 1024, B = 32, k = 8), and
prints the forest size, transfers and peak. Times are from Lean's interpreter, measured
with `timeIt`.
-/

open ExtCC

/-- A machine from its parameters. -/
def mk (M B k c : Nat) (h1 : 0 < B) (h2 : 2 ≤ k) (h3 : 2 ≤ c) (h4 : B ∣ M)
    (h5 : (k + 1) * B ≤ M) : Machine :=
  { M := M, B := B, k := k, c := c,
    B_pos := h1, two_le_k := h2, two_le_c := h3, B_dvd_M := h4, merge_fits := h5 }

def small := mk 64 8 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)
def big := mk 1024 32 8 2 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Time `cc` on a random graph with `m` edges on machine `P`. -/
def timeCC (P : Machine) (m : Nat) : IO Unit := do
  let E := randomGraph m (m / 2) m
  IO.println s!"M = {P.M}, B = {P.B}: |E| = {E.length}"
  let ((r, st), ms) ← timeIt s!"cc {m}" (large := true) fun _ => (do
    let ⟨s, _⟩ ← DevStream.ofList (P := P) E
    let ⟨F, _⟩ ← cc s
    pure F.length).measure
  let arcs := match r with | .ok k => k | .error _ => 0
  IO.println s!"  arcs = {arcs}, reads = {st.reads}, writes = {st.writes}, \
    peak = {st.peak}, {ms} ms"

#eval do
  for m in [1000, 2000, 4000, 8000] do timeCC small m
  for m in [4000, 8000, 16000, 32000] do timeCC big m
