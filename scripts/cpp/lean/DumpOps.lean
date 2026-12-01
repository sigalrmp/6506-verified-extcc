import ExtCC.Device
import ExtCC.Device.Instance
import ExtCC.CC
import Bench
import Workload

/-!
Exact device counters from the Lean device, for checking the C++ port operation by
operation (`unit dump-ops` prints the same lines from the C++ device).

Run from the main checkout: `lake env lean --run <path>/DumpOps.lean`.

Each line is `OP MACHINE ARGS : reads writes held peak skips | OUTPUT`, where OUTPUT is the
output length, except for `cc`, where it is the forest's arcs as `p c` pairs, in order.
-/

open ExtCC

def statsStr (st : DevStats) : String :=
  s!"{st.reads} {st.writes} {st.held} {st.peak} {st.skips}"

def resStr {β : Type} (fmt : β → String) : Except DevError β → String
  | .ok b => fmt b
  | .error e => s!"error {reprStr e}"

def machines : List (Nat × Nat × Nat × Nat) := [(6, 2, 2, 2), (9, 3, 2, 2), (3, 1, 2, 2), (8, 2, 3, 2)]

def fms : List (String × (Nat → Option Nat)) :=
  [("some", some), ("evens", fun x => if x % 2 == 0 then some (x / 2) else none),
   ("none", fun _ => none), ("drop1mod3", fun x => if x % 3 == 1 then none else some x)]

def keyings (n : Nat) : List (String × (Nat → Nat)) :=
  [("const", fun _ => 7), ("mod3", fun i => (i * 7 + 3) % 3), ("mod50", fun i => (i * 7 + 3) % 50),
   ("desc", fun i => n - i)]

def sortedKeys (seed n range : Nat) : List (Nat × Nat) :=
  let keys := (List.range n).map fun i => (seed * 7919 + i * i * 31 + i * 17) % range
  (keys.mergeSort (· ≤ ·)).zipIdx

def arcsStr (F : List (Nat × Nat)) : String :=
  " ".intercalate (F.map fun (p, c) => s!"{p} {c}")

def graphs : List (String × List (Nat × Nat)) :=
  ((List.range 10).flatMap fun seed =>
    [(s!"rg{seed}a", randomGraph seed 5 (seed % 9)), (s!"rg{seed}b", randomGraph seed 12 (seed % 25 + 5)),
     (s!"rg{seed}c", randomGraph seed 40 (seed % 33 + 8))]) ++
  [("rg300s0", randomGraph 0 100 300), ("rg300s1", randomGraph 1 60 300),
   ("grid6", generate (.grid 6 6) 0), ("path50", generate (.path 50) 1),
   ("cubes", generate (.cubes 2 4 4 1) 0), ("gnm", generate (.gnm 40 100) 1),
   ("gridNoPerm", generate (.grid 5 7) 2 false)]

def linesFor (P : Machine) (tag : String) : Array String := Id.run do
  let mut out : Array String := #[]
  for (fname, f) in fms do
    for n in [0:20] do
      let (r, st) := (do
        let ⟨s, _⟩ ← DevStream.ofList (P := P) (List.range n)
        let ⟨t, _⟩ ← DevStream.filterMap f s
        pure t.length).measure
      out := out.push s!"filterMap {tag} {fname} {n} : {statsStr st} | {resStr toString r}"
  for n in [0:20] do
    let (r, st) := (do
      let ⟨s, _⟩ ← DevStream.ofList (P := P) (List.range n)
      let ⟨p, _⟩ ← DevStream.split s
      pure (p.1.length + p.2.length)).measure
    out := out.push s!"split {tag} {n} : {statsStr st} | {resStr toString r}"
  for a in [0:10] do
    for b in [0:10] do
      let (r, st) := (do
        let ⟨s, _⟩ ← DevStream.ofList (P := P) (List.range a)
        let ⟨t, _⟩ ← DevStream.ofList (P := P) (List.range b)
        let ⟨u, _⟩ ← DevStream.append s t
        pure u.length).measure
      out := out.push s!"append {tag} {a} {b} : {statsStr st} | {resStr toString r}"
  for n in [0:P.M + 1] do
    let (r, st) := (do
      let ⟨s, _⟩ ← DevStream.ofList (P := P) (List.range n)
      if h : s.length ≤ P.M then
        let ⟨l, _⟩ ← DevStream.load s h
        pure l.length
      else pure 0).measure
    out := out.push s!"load {tag} {n} : {statsStr st} | {resStr toString r}"
  for n in [0:20] do
    let (r, st) := (do
      let ⟨s, _⟩ ← DevStream.store (P := P) (List.range n)
      pure s.length).measure
    out := out.push s!"store {tag} {n} : {statsStr st} | {resStr toString r}"
  for n in [0:40] do
    for (kname, key) in keyings n do
      let l := (List.range n).map fun i => (key i, i)
      let (r, st) := (do
        let ⟨s, _⟩ ← DevStream.ofList (P := P) l
        let ⟨t, _⟩ ← DevStream.sortBy Prod.fst s
        pure t.length).measure
      out := out.push s!"sort {tag} {kname} {n} : {statsStr st} | {resStr toString r}"
  for na in [0:13] do
    for nb in [0:13] do
      for range in [1, 3, 8] do
        for seed in [0, 1] do
          let (r, st) := (do
            let ⟨s, _⟩ ← DevStream.ofList (P := P) (sortedKeys seed na range)
            let ⟨t, _⟩ ← DevStream.ofList (P := P) (sortedKeys (seed + 5) nb range)
            let ⟨u, _⟩ ← DevStream.mergeJoin Prod.fst Prod.fst Prod.mk s t
            pure u.length).measure
          out := out.push s!"join {tag} {na} {nb} {range} {seed} : {statsStr st} | {resStr toString r}"
  for (gname, E) in graphs do
    let (r, st) := (do
      let ⟨s, _⟩ ← DevStream.ofList (P := P) E
      let ⟨F, _⟩ ← cc s
      pure F.toList).measure
    out := out.push s!"cc {tag} {gname} : {statsStr st} | {resStr arcsStr r}"
  pure out

def main : IO UInt32 := do
  let stdout ← IO.getStdout
  for (M, B, k, c) in machines do
    match Bench.machine? M B k c with
    | none => IO.eprintln s!"invalid machine {M} {B} {k} {c}"; return 1
    | some P =>
      for l in linesFor P s!"M{M}B{B}k{k}" do
        stdout.putStrLn l
  pure 0
