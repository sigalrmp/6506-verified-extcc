import Workload
import Bench

/-!
Reference output from the Lean generators, for checking the C++ port.

Run from the main checkout (where `Workload` and `Bench` are built):

    lake env lean --run <path>/DumpEdges.lean edges FAMILY P1 .. Pk SEED PERMUTE
    lake env lean --run <path>/DumpEdges.lean specs
    lake env lean --run <path>/DumpEdges.lean batch LISTFILE OUTDIR

`edges` prints the edges of `generate f seed permute`, one `u v` per line; FAMILY is
`gnm n m`, `grid w h`, `cubes layers w h d` or `path n`, PERMUTE is `true` or `false`.
`specs` prints the `main` sweep's specs in order, one per line:
`family,params,permute,seed,M,B,k,c`.
`batch` reads lines `FAMILY P1 .. Pk SEED PERMUTE` from LISTFILE and writes the edges of
line i (from 0) to OUTDIR/i.txt, in the format of `edges`.
-/

def parseFamily : List Nat → String → Option Family
  | [n, m], "gnm" => some (.gnm n m)
  | [w, h], "grid" => some (.grid w h)
  | [l, w, h, d], "cubes" => some (.cubes l w h d)
  | [n], "path" => some (.path n)
  | _, _ => none

/-- The graph named by `FAMILY P1 .. Pk SEED PERMUTE`. -/
def graphOf (args : List String) : Option (List (Nat × Nat)) :=
  match args with
  | fam :: rest =>
    let nums := rest.dropLast.dropLast.filterMap String.toNat?
    let seed? := (rest.dropLast.getLast?).bind String.toNat?
    let permute := rest.getLast? == some "true"
    match parseFamily nums fam, seed? with
    | some f, some seed => some (generate f seed permute)
    | _, _ => none
  | [] => none

/-- The edges as text, one `u v` per line. -/
def edgeText (E : List (Nat × Nat)) : String :=
  E.foldl (fun acc (u, v) => acc ++ s!"{u} {v}\n") ""

def main (args : List String) : IO UInt32 := do
  match args with
  | ["batch", list, outDir] =>
    let lines := (← IO.FS.lines list).toList.filter (· != "")
    for (line, i) in lines.zipIdx do
      match graphOf (line.splitOn " ") with
      | some E => IO.FS.writeFile s!"{outDir}/{i}.txt" (edgeText E)
      | none => IO.eprintln s!"bad line: {line}"; return 1
    pure 0
  | ["specs"] =>
    match Bench.sweeps.lookup "main" with
    | none => IO.eprintln "no main sweep"; pure 1
    | some specs =>
      let out ← IO.getStdout
      for s in specs do
        out.putStrLn s!"{s.family.name},{s.family.params},{s.permute},{s.seed},{s.M},{s.B},{s.k},{s.c}"
      pure 0
  | "edges" :: rest =>
    match graphOf rest with
    | some E => (← IO.getStdout).putStr (edgeText E); pure 0
    | none => IO.eprintln "bad arguments"; pure 1
  | _ => IO.eprintln "usage: edges FAMILY P.. SEED PERMUTE | specs | batch LISTFILE OUTDIR"; pure 1
