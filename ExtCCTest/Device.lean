module

import ExtCC.Device
meta import ExtCC.Device
import ExtCC.Device.Instance
meta import ExtCC.Device.Instance
import ExtCC.Proofs.IO
import ExtCC.Proofs.Relabel
import ExtCC.Proofs.Contract
import ExtCC.Stream

/-!
# Tests: the simulated block device, scan-like operations

For each operation, on every input length up to a bound (empty streams, exact multiples of
B and partial last blocks all occur): the run succeeds, the result agrees with the
operation's law in `ExtCC/Laws.lean`, outputs pass `wellFormed`, the blocks read and
written equal the scans of the inputs and outputs exactly (the operation's budget), every buffer is
released at the end (`held = 0`), and the peak of buffered records stays within a stated
number of blocks. Inputs are built with
the uncharged `ofList` in the same run. Also: malformed blocks are rejected with a pinned
error, and axioms are pinned.
-/

open ExtCC

/-- A small machine: M = 6, B = 2, k = 2, c = 2. -/
def dev : Machine :=
  { M := 6, B := 2, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- A machine with 3-record blocks, so partial blocks hold 1 or 2 records:
M = 9, B = 3, k = 2, c = 2. -/
def dev3 : Machine :=
  { M := 9, B := 3, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- Inputs: `[0, 1, …, n-1]` for every `n ≤ 13`. -/
def lens : List Nat := List.range 14

/-- The error of a run, if it failed. -/
def errOf {β : Type} : Except DevError β → Option DevError
  | .ok _ => none
  | .error e => some e

/-! ## `ofList` / `toList` -/

/-- `ofList` of `[0, n)` succeeds, costs nothing, and `toList` reads it back. -/
def ofListOk (P : Machine) (n : Nat) : Bool :=
  match (DevStream.ofList (P := P) (List.range n)).measure with
  | (.ok ⟨s, _⟩, st) => s.wellFormed && s.toList == List.range n && s.length == n && st == {}
  | (.error _, _) => false

#guard lens.all (ofListOk dev)
#guard lens.all (ofListOk dev3)

/-! ## The runtime check rejects malformed blocks

A `DevStream` carries its invariant. Every operation builds its stream from a proof; only
`ofBlocks`, which takes arbitrary blocks, checks them at run time (`build`), tested here. -/

/-- Build a stream on `dev` from raw blocks; the error, if the check rejects them. -/
def ofBlocksErr (blocks : Array (Array Nat)) (n : Nat) : Option DevError :=
  errOf (DevStream.ofBlocks (P := dev) blocks n).measure.1

-- The right shape for 5 records in blocks of 2, and for the empty stream.
#guard ofBlocksErr #[#[0, 1], #[2, 3], #[4]] 5 == none
#guard ofBlocksErr #[] 0 == none
-- Wrong length.
#guard ofBlocksErr #[#[0, 1], #[2, 3], #[4]] 4 == some (.malformed "ofBlocks" 4 [2, 2, 1])
#guard ofBlocksErr #[#[0, 1], #[2, 3], #[4]] 6 == some (.malformed "ofBlocks" 6 [2, 2, 1])
-- A partial block before the last.
#guard ofBlocksErr #[#[0, 1], #[2], #[3, 4]] 5 == some (.malformed "ofBlocks" 5 [2, 1, 2])
-- An empty last block.
#guard ofBlocksErr #[#[0, 1], #[2, 3], #[]] 4 == some (.malformed "ofBlocks" 4 [2, 2, 0])
#guard ofBlocksErr #[#[]] 0 == some (.malformed "ofBlocks" 0 [0])
-- An oversized block.
#guard ofBlocksErr #[#[0, 1, 2], #[3, 4]] 5 == some (.malformed "ofBlocks" 5 [3, 2])

-- `ofBlocks` counts nothing, and an accepted stream reads back.
#guard (DevStream.ofBlocks (P := dev) #[#[0, 1], #[2]] 4).measure.2 == {}
#guard match (DevStream.ofBlocks (P := dev) #[#[0, 1], #[2]] 3).measure.1 with
  | .ok s => s.toList == [0, 1, 2] && s.wellFormed
  | .error _ => false

/-! ## `filterMap` -/

/-- `filterMap f` on `[0, n)`: succeeds, same records as `List.filterMap`, well formed
(proved; checked here anyway), reads ⌈n/B⌉ blocks, writes ⌈n'/B⌉ for the n' records kept.
Peak ≤ 2B: the input block and the output block. -/
def filterMapOk (P : Machine) (f : Nat → Option Nat) (n : Nat) : Bool :=
  let l := List.range n
  let out := l.filterMap f
  match (do
      let ⟨s, _⟩ ← DevStream.ofList (P := P) l
      let ⟨t, _⟩ ← DevStream.filterMap f s
      pure t).measure with
  | (.ok t, st) =>
    t.toList == out && t.length == out.length && t.wellFormed &&
      st.reads == P.scan n && st.writes == P.scan out.length &&
      st.held == 0 && st.peak ≤ 2 * P.B
  | (.error _, _) => false

/-- Keep the evens, halved. -/
def evensHalved (x : Nat) : Option Nat := if x % 2 == 0 then some (x / 2) else none

#guard lens.all (filterMapOk dev evensHalved)
#guard lens.all (filterMapOk dev3 evensHalved)
#guard lens.all (filterMapOk dev some)
#guard lens.all (filterMapOk dev3 some)
#guard lens.all (filterMapOk dev fun _ => none)
#guard lens.all (filterMapOk dev3 fun x => if x % 3 == 1 then none else some x)

-- Keeping every record, the peak is exactly 2·min(n, B): a full input block and a full
-- output block are held together just before the output block is written.
#guard lens.all fun n =>
  match (do
      let ⟨s, _⟩ ← DevStream.ofList (P := dev3) (List.range n)
      let ⟨t, _⟩ ← DevStream.filterMap some s
      pure t).measure with
  | (.ok _, st) => st.peak == 2 * min n dev3.B
  | (.error _, _) => false

/-! ## `split` -/

/-- `split` on `[0, n)`: succeeds, `take`/`drop` at ⌊n/2⌋, both well formed, reads
⌈n/B⌉ blocks, writes ⌈⌊n/2⌋/B⌉ + ⌈⌈n/2⌉/B⌉. Peak ≤ 3B: the input block and both
output blocks. -/
def splitOk (P : Machine) (n : Nat) : Bool :=
  let l := List.range n
  match (do
      let ⟨s, _⟩ ← DevStream.ofList (P := P) l
      let ⟨p, _⟩ ← DevStream.split s
      pure p).measure with
  | (.ok (t₁, t₂), st) =>
    t₁.toList == l.take (n / 2) && t₂.toList == l.drop (n / 2) &&
      t₁.wellFormed && t₂.wellFormed &&
      st.reads == P.scan n && st.writes == P.scan (n / 2) + P.scan (n - n / 2) &&
      st.held == 0 && st.peak ≤ 3 * P.B
  | (.error _, _) => false

#guard lens.all (splitOk dev)
#guard lens.all (splitOk dev3)

/-! ## `append` -/

/-- `append` of `[0, a)` and `[100, 100 + b)`: succeeds, `++`, well formed, reads
⌈a/B⌉ + ⌈b/B⌉ blocks, writes ⌈(a + b)/B⌉. Peak ≤ 2B: an input block and the output
block. -/
def appendOk (P : Machine) (a b : Nat) : Bool :=
  let l₁ := List.range a
  let l₂ := (List.range b).map (· + 100)
  match (do
      let ⟨s, _⟩ ← DevStream.ofList (P := P) l₁
      let ⟨t, _⟩ ← DevStream.ofList l₂
      let ⟨u, _⟩ ← DevStream.append s t
      pure u).measure with
  | (.ok u, st) =>
    u.toList == l₁ ++ l₂ && u.length == a + b && u.wellFormed &&
      st.reads == P.scan a + P.scan b && st.writes == P.scan (a + b) &&
      st.held == 0 && st.peak ≤ 2 * P.B
  | (.error _, _) => false

#guard (List.range 8).all fun a => (List.range 8).all fun b => appendOk dev a b
#guard (List.range 8).all fun a => (List.range 8).all fun b => appendOk dev3 a b

/-! ## `load` and `store` -/

/-- `load` of `[0, n)` (n ≤ M): succeeds, the records, reads ⌈n/B⌉ blocks, writes
nothing. Peak ≤ B: the block being read (the returned list belongs to algorithm code). -/
def loadOk (P : Machine) (n : Nat) (h : n ≤ P.M) : Bool :=
  match (do
      let ⟨s, hs⟩ ← DevStream.ofList (P := P) (List.range n)
      let ⟨l, _⟩ ← DevStream.load s (by simpa [hs] using h)
      pure l).measure with
  | (.ok l, st) =>
    l == List.range n && st.reads == P.scan n && st.writes == 0 &&
      st.held == 0 && st.peak ≤ P.B
  | (.error _, _) => false

#guard loadOk dev 0 (by decide) && loadOk dev 1 (by decide) && loadOk dev 4 (by decide) &&
  loadOk dev 5 (by decide) && loadOk dev 6 (by decide)
#guard loadOk dev3 2 (by decide) && loadOk dev3 7 (by decide) && loadOk dev3 9 (by decide)

/-- `store` of `[0, n)`: succeeds, the records, well formed (proved; checked here
anyway), writes ⌈n/B⌉ blocks, reads nothing. Peak ≤ B: the output block (the list
belongs to algorithm code). -/
def storeOk (P : Machine) (n : Nat) : Bool :=
  match (DevStream.store (P := P) (List.range n)).measure with
  | (.ok ⟨s, _⟩, st) =>
    s.toList == List.range n && s.length == n && s.wellFormed &&
      st.reads == 0 && st.writes == P.scan n && st.held == 0 && st.peak ≤ P.B
  | (.error _, _) => false

#guard lens.all (storeOk dev)
#guard lens.all (storeOk dev3)

/-! ## Axioms: the device uses only the standard axioms -/

/--
info: 'ExtCC.DevStream.filterMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DevStream.filterMap

/--
info: 'ExtCC.DevStream.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DevStream.split

/--
info: 'ExtCC.DevStream.append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DevStream.append

/--
info: 'ExtCC.DevStream.store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DevStream.store

/--
info: 'ExtCC.DevStream.ofList' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DevStream.ofList

/--
info: 'ExtCC.DevStream.load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DevStream.load

/--
info: 'ExtCC.DevStream.sortBy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DevStream.sortBy

/--
info: 'ExtCC.DevStream.mergeJoin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DevStream.mergeJoin

/-! The `ExtMem` instance, through which `cc` runs on the device. -/

/--
info: 'ExtCC.instExtMemDevice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms instExtMemDevice

/-- info: 'ExtCC.wellFormed_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wellFormed_empty

/--
info: 'ExtCC.WellFormed.sum_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WellFormed.sum_size

/-! The main theorems use only the standard axioms. -/

/-- info: 'ExtCC.time_relabel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_relabel_le

/-- info: 'ExtCC.time_contract_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms time_contract_le

/-- info: 'ExtCC.relabel_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relabel_perm

/-- info: 'ExtCC.contract_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contract_perm

/-- info: 'ExtCC.instLawfulModelStream' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms instLawfulModelStream
