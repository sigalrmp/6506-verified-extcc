module

public import ExtCC.Cost
public import ExtCC.Device
public import Workload
import ExtCC.CC
import ExtCC.Device.Instance
import ExtCC.Stream
import ExtCC.Proofs.CCBound
import Timing

/-!
# Benchmark harness

The per-run logic and the sweeps behind the `bench` executable (`scripts/bench/Main.lean`).
One run generates a graph (`Workload.generate`), runs `cc` on the simulated device, and
records, for the device's machine:

* the device's block reads and writes, the merge-join blocks it skipped (`DevStats.skips`:
  blocks of `bs` never read because `as` ran out; not transfers), and its peak (records held
  in device buffers);
* the proof model's exact charge `(cc E).time` with `exactCosts`, only when |E| is at most
  a limit (the proof model's `mergeJoin` is a list lookup, so its run time is quadratic);
* `ccBound P |E|` (the recurrence, proved ≥ the charge by `time_cc_le`) and the closed form
  (200 + 64·d)·sort(|E|) with d = ⌈log₂⌈|E|/M⌉⌉ (`time_cc_le_affine`);
* a sanity field: `ok`, or the relations that fail among transfers ≤ charge ≤ `ccBound`,
  transfers + skips = charge (when c = 2), transfers ≤ `ccBound`, `ccBound` ≤ closed form,
  peak ≤ M. Only `ccBound` ≤ closed form and charge ≤ `ccBound` are theorems; the device's
  relations are measured.

Transfers count only `cc`'s own I/O: the input is put on the device with the uncharged
`ofList`, and the charge leaves out the proof model's initial `store` likewise.
-/

public section

namespace Bench

open ExtCC Cslib.Algorithms.Lean

/-- The machine with these parameters, if they meet `Machine`'s constraints. -/
def machine? (M B k c : Nat) : Option Machine :=
  if h : 0 < B ∧ 2 ≤ k ∧ 2 ≤ c ∧ B ∣ M ∧ (k + 1) * B ≤ M then
    some { M := M, B := B, k := k, c := c, B_pos := h.1, two_le_k := h.2.1,
           two_le_c := h.2.2.1, B_dvd_M := h.2.2.2.1, merge_fits := h.2.2.2.2 }
  else none

/-- One benchmark run: the graph and the machine. -/
structure Spec where
  family : Family
  seed : Nat
  permute : Bool := true
  M : Nat
  B : Nat
  k : Nat
  c : Nat := 2
  deriving Repr, BEq, DecidableEq

/-- The measurements of one run (times in milliseconds; 0 when not timed). -/
structure Row where
  spec : Spec
  edges : Nat := 0
  closedD : Nat := 0
  arcs : Nat := 0
  reads : Nat := 0
  writes : Nat := 0
  skips : Nat := 0
  peak : Nat := 0
  charge : Option Nat := none
  bound : Nat := 0
  closed : Nat := 0
  sortE : Nat := 0
  scanE : Nat := 0
  msDevice : Nat := 0
  msCharge : Option Nat := none
  status : String := "ok"
  sanity : String := ""
  deriving Repr

/-- `cc` on the device: the number of arcs (or the device's error) and the counters. -/
def deviceRun (P : Machine) (E : List (Nat × Nat)) : Except DevError Nat × DevStats :=
  (do
    let ⟨s, _⟩ ← DevStream.ofList (P := P) E
    let ⟨F, _⟩ ← cc s
    pure F.length).measure

/-- The proof model's charge for `cc E` with `exactCosts`, without the initial `store`. -/
def modelCharge (P : Machine) (E : List (Nat × Nat)) : Nat :=
  (cc (ExtMem.store (S := ModelStream P (exactCosts P)) E).ret.1).time

/-- The closed form's d = ⌈log₂⌈n/M⌉⌉ (`time_cc_le_affine`), computed from n and M. It is
not a measured recursion depth: the recursion on G′ can stop earlier when contraction
leaves fewer than ⌈n/2⌉ edges. d ≥ 1 exactly when n > M, i.e. when `cc` recurses. -/
def closedD (P : Machine) (n : Nat) : Nat :=
  Nat.clog 2 (n ⌈/⌉ P.M)

/-- The closed form of `time_cc_le_affine`: (200 + 64·d)·sort(n). -/
def closedForm (P : Machine) (n : Nat) : Nat :=
  (200 + 64 * closedD P n) * P.sort n

/-- `ok`, or the failed relations, `;`-separated. With c = 2 the charge is exactly what the
device would transfer if every merge-join read all of `bs`, so transfers + skips must equal
it; with another c the sort's charge differs from the device's 2 transfers per block per
pass, and that relation is not checked. -/
def sanity (M c transfers skips peak : Nat) (charge : Option Nat) (bound closed : Nat) :
    String :=
  let checks := [(charge.all (transfers ≤ ·), "transfers>charge"),
    (charge.all fun ch => c != 2 || transfers + skips == ch, "transfers+skips≠charge"),
    (charge.all (· ≤ bound), "charge>ccBound"), (transfers ≤ bound, "transfers>ccBound"),
    (bound ≤ closed, "ccBound>closed"), (peak ≤ M, "peak>M")]
  let bad := checks.filterMap fun (ok, msg) => if ok then none else some msg
  if bad.isEmpty then "ok" else ";".intercalate bad

/-- A row from the measurements of a run. -/
def assemble (s : Spec) (P : Machine) (n : Nat) (dev : Except DevError Nat × DevStats)
    (charge : Option Nat) (msDevice : Nat) (msCharge : Option Nat) : Row :=
  let (res, st) := dev
  let bound := ccBound P n
  let closed := closedForm P n
  let base : Row :=
    { spec := s, edges := n, closedD := closedD P n, reads := st.reads, writes := st.writes,
      skips := st.skips, peak := st.peak, charge := charge, bound := bound, closed := closed,
      sortE := P.sort n, scanE := P.scan n, msDevice := msDevice, msCharge := msCharge }
  match res with
  | .ok arcs =>
    let san := sanity P.M P.c (st.reads + st.writes) st.skips st.peak charge bound closed
    { base with arcs := arcs, sanity := san }
  | .error e => { base with status := s!"device error: {reprStr e}", sanity := "error" }

/-- A run without timing (times 0): for tests. -/
def measure (chargeLimit : Nat) (s : Spec) : Row :=
  match machine? s.M s.B s.k s.c with
  | none => { spec := s, status := "invalid machine", sanity := "error" }
  | some P =>
    let E := generate s.family s.seed s.permute
    let n := E.length
    let charge := if n ≤ chargeLimit then some (modelCharge P E) else none
    assemble s P n (deviceRun P E) charge 0 (charge.map fun _ => 0)

/-- A timed run. The graph is generated (and its length forced) before the clock starts;
the device time covers `ofList` and `cc`. -/
def runSpec (chargeLimit : Nat) (s : Spec) : IO Row := do
  match machine? s.M s.B s.k s.c with
  | none => pure { spec := s, status := "invalid machine", sanity := "error" }
  | some P =>
    let E := generate s.family s.seed s.permute
    let n := E.length
    let (dev, msD) ← timeIt "device" (fun _ => deviceRun P E) (large := n ≥ 4096)
    if n ≤ chargeLimit then
      let (ch, msC) ← timeIt "charge" (fun _ => modelCharge P E) (large := n ≥ 4096)
      pure (assemble s P n dev (some ch) msD (some msC))
    else
      pure (assemble s P n dev none msD none)

/-! ## CSV -/

/-- The CSV header; `Row.toCsv` gives the fields in this order. -/
def csvHeader : String :=
  "family,params,permute,seed,edges,M,B,k,c,closedD,arcs,reads,writes,transfers,skips,peak," ++
  "charge,ccBound,closed,sortE,scanE,msDevice,msCharge,status,sanity"

/-- An optional number as a CSV field (empty when absent). -/
def optField : Option Nat → String
  | some n => toString n
  | none => ""

/-- A free-text CSV field: commas replaced by `;`, so the field cannot split. -/
def csvField (t : String) : String :=
  t.map fun ch => if ch == ',' then ';' else ch

/-- The row as a CSV line. Numeric fields contain no commas; the free-text fields
(family, params, status, sanity) go through `csvField`, since `status` can hold a device
error's `repr`, which may contain commas. -/
def Row.toCsv (r : Row) : String :=
  let s := r.spec
  ",".intercalate [csvField s.family.name, csvField s.family.params, toString s.permute,
    toString s.seed, toString r.edges, toString s.M, toString s.B, toString s.k, toString s.c,
    toString r.closedD, toString r.arcs, toString r.reads, toString r.writes,
    toString (r.reads + r.writes), toString r.skips, toString r.peak, optField r.charge,
    toString r.bound, toString r.closed, toString r.sortE, toString r.scanE,
    toString r.msDevice, optField r.msCharge, csvField r.status, csvField r.sanity]

/-! ## Sweeps -/

/-- ⌊√m⌋, by bisection. -/
def isqrt (m : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := m + 1
  for _ in [0:128] do
    if hi - lo ≤ 1 then break
    let mid := (lo + hi) / 2
    if mid * mid ≤ m then lo := mid else hi := mid
  pure lo

/-- Layers in the sweeps' cubes instances. -/
def cubesLayers : Nat := 16

/-- A family shape whose instances are scaled to a target edge count. -/
inductive Kind where
  /-- G(n, m) with m/n = `density`. -/
  | gnm (density : Nat)
  /-- A square 4-neighbour grid. -/
  | grid
  /-- `cubesLayers` square generalized grids of distance 1. -/
  | cubes
  /-- A path. -/
  | path
  deriving Repr, BEq

/-- The instance of `kind` with at most `m` edges (and close to `m`). For G(n, m),
n = max(m/density, 2⌊√m⌋ + 2), so that at most half of all possible edges are drawn (on
small m the density is then below the nominal one; the CSV records n). -/
def Kind.instance (m : Nat) : Kind → Family
  | .gnm density => .gnm (max (m / density) (2 * isqrt m + 2)) m
  | .grid => let w := isqrt (m / 2); .grid w w
  | .cubes => let w := isqrt (m / (4 * cubesLayers)); .cubes cubesLayers w w 1
  | .path => .path (m + 1)

/-- Every family of the sweeps: G(n, m) at m/n = 2, 5, 10, 20 (Brodal et al.'s G(n, p)
densities), the grid, cubes and the path. -/
def allKinds : List Kind := [.gnm 2, .gnm 5, .gnm 10, .gnm 20, .grid, .cubes, .path]

/-- The merge fan-in of a sweep's machines. -/
inductive FanIn where
  /-- k = M/B − 1: as many input buffers as fit beside one output buffer. -/
  | textbook
  /-- The same k on every machine. -/
  | fixed (k : Nat)
  deriving Repr, BEq

/-- The fan-in for memory `M` and block size `B`. -/
def FanIn.k (M B : Nat) : FanIn → Nat
  | .textbook => M / B - 1
  | .fixed k => k

/-- The specs for every combination of machine, size, seed, family and fan-in in `fanIns`,
with c = 2, each distinct spec once: where two fan-ins give the same k (textbook k = 3
against `.fixed 3`), the run appears once. Runs for the same graph and machine are
adjacent, in the order of `fanIns`. The path is left out on machines with M > `pathMaxM`:
its base case runs about one pass per vertex of a path leaf, so in-memory time grows like
M² per leaf. Plots and reports must say that the path has no data point for M > `pathMaxM`
(M = 4096 in the main sweep). -/
def specGrid (machines : List (Nat × Nat)) (sizes seeds : List Nat) (kinds : List Kind)
    (fanIns : List FanIn := [.textbook]) (pathMaxM : Nat := 1024) : List Spec :=
  List.eraseDups <|
    machines.flatMap fun (M, B) => sizes.flatMap fun m => seeds.flatMap fun seed =>
      -- No path runs above `pathMaxM`: plots and reports must state this gap.
      (kinds.filter fun kd => kd != .path || M ≤ pathMaxM).flatMap fun kd =>
        fanIns.map fun fi =>
          { family := kd.instance m, seed := seed, M := M, B := B, k := fi.k M B }

/-- Machines of the main sweep: M ∈ {64, 256, 1024, 4096} at B = 16, and
B ∈ {4, 64, 256} at M = 1024. -/
def mainMachines : List (Nat × Nat) :=
  [(64, 16), (256, 16), (1024, 16), (4096, 16), (1024, 4), (1024, 64), (1024, 256)]

/-- The target sizes of the main sweep. -/
def mainSizes : List Nat := [2 ^ 12, 2 ^ 14, 2 ^ 16, 2 ^ 18]

/-- The named sweeps. `main` runs every graph and machine with two fan-ins: the textbook
k = M/B − 1 (so k changes with M/B) and k = 3 throughout (so only M and B change); the
`k` column selects the series. Where the textbook k is 3, one run serves both. -/
def sweeps : List (String × List Spec) :=
  [("tiny", specGrid [(64, 16), (256, 16)] [2 ^ 8, 2 ^ 10] [0] allKinds),
   ("mem14", specGrid [(1024, 16)] [2 ^ 14] [0] allKinds),
   ("mem16", specGrid [(1024, 16)] [2 ^ 16] [0] allKinds),
   ("main", specGrid mainMachines mainSizes [0, 1] allKinds [.textbook, .fixed 3])]

/-! ## Command line -/

/-- The default limit on |E| for computing the exact charge. -/
def defaultChargeLimit : Nat := 2 ^ 14

/-- A command of the `bench` executable. -/
inductive Cmd where
  /-- List the sweeps with their sizes. -/
  | list
  /-- Run (or with `dryRun`, only describe) a sweep, writing CSV to `out` or stdout. -/
  | sweep (name : String) (dryRun : Bool) (out : Option String) (chargeLimit : Nat)
  deriving Repr, BEq

/-- Usage text. -/
def usage : String :=
  "usage: bench list\n" ++
  "       bench sweep NAME [--dry-run] [--out FILE] [--charge-limit N]"

/-- Parse the options after `sweep NAME`. -/
def parseSweepOpts (name : String) : List String → Bool → Option String → Nat → Except String Cmd
  | [], d, o, l => .ok (.sweep name d o l)
  | "--dry-run" :: rest, _, o, l => parseSweepOpts name rest true o l
  | "--out" :: f :: rest, d, _, l => parseSweepOpts name rest d (some f) l
  | "--charge-limit" :: n :: rest, d, o, _ =>
    match n.toNat? with
    | some l => parseSweepOpts name rest d o l
    | none => .error s!"--charge-limit: not a number: {n}"
  | a :: _, _, _, _ => .error s!"unknown option: {a}"

/-- Parse the command line. -/
def parseArgs : List String → Except String Cmd
  | ["list"] => .ok .list
  | "sweep" :: name :: rest => parseSweepOpts name rest false none defaultChargeLimit
  | _ => .error usage

/-- Sizes of a sweep: runs, how many have the textbook fan-in k = M/B − 1 and how many
k = 3 (a run with textbook k = 3 counts in both), runs with the exact charge, total and
largest |E|. -/
def describe (chargeLimit : Nat) (specs : List Spec) : String :=
  let ns := specs.map fun s => s.family.numEdges
  let charged := (ns.filter (· ≤ chargeLimit)).length
  let textbook := (specs.filter fun s => s.k == s.M / s.B - 1).length
  let k3 := (specs.filter fun s => s.k == 3).length
  s!"{specs.length} runs ({textbook} with k = M/B − 1, {k3} with k = 3), " ++
    s!"{charged} with the exact charge (|E| ≤ {chargeLimit}), " ++
    s!"total |E| = {ns.sum}, largest |E| = {ns.foldl max 0}"

/-- Run a sweep, writing one CSV line per run as it finishes (flushed, so a partial run
keeps its rows) and progress to stderr. -/
def runSweep (specs : List Spec) (chargeLimit : Nat) (h : IO.FS.Stream) : IO Unit := do
  h.putStrLn csvHeader
  h.flush
  let total := specs.length
  for (s, i) in specs.zipIdx do
    IO.eprintln s!"[{i + 1}/{total}] {s.family.name} {s.family.params} seed={s.seed} \
      M={s.M} B={s.B} k={s.k}"
    let r ← runSpec chargeLimit s
    h.putStrLn r.toCsv
    h.flush

/-- The `bench` executable. -/
def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg => IO.eprintln msg; pure 1
  | .ok .list =>
    for (name, specs) in sweeps do
      IO.println s!"{name}: {describe defaultChargeLimit specs}"
    pure 0
  | .ok (.sweep name dryRun out chargeLimit) =>
    match sweeps.lookup name with
    | none => IO.eprintln s!"unknown sweep: {name}"; pure 1
    | some specs =>
      if dryRun then
        IO.println s!"{name}: {describe chargeLimit specs}"
        pure 0
      else
        match out with
        | some f =>
          IO.FS.withFile f .write fun h => runSweep specs chargeLimit (IO.FS.Stream.ofHandle h)
        | none => runSweep specs chargeLimit (← IO.getStdout)
        pure 0

end Bench
