module

import ExtCC.Device
meta import ExtCC.Device

/-!
# Tests: the device's external merge sort

On several machines, for every length up to a bound (n = 0, lengths that aren't multiples
of B or M, and n > k·M, which needs two or more merge levels), with many duplicate keys,
`sortBy` must:
* succeed and give exactly `List.mergeSort` by the key (the stable-sort law); records are
  (key, input index), so this also checks that equal keys keep their input order;
* give a well-formed stream;
* read and write ⌈n/B⌉·(1 + ⌈log_k ⌈n/M⌉⌉) blocks each (run formation plus one pass per
  merge level), so the total is `P.sort n` when c = 2 and at most `P.sort n` for c ≥ 2;
* release every buffer, with peak exactly min(n, M): run formation holds up to M records,
  and a merge pass holds at most (k + 1)·B ≤ M.
-/

open ExtCC

/-- M = 6, B = 2, k = 2, c = 2: k·M = 12. -/
def m6 : Machine :=
  { M := 6, B := 2, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 9, B = 3, k = 2, c = 2. -/
def m9 : Machine :=
  { M := 9, B := 3, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 8, B = 2, k = 3, c = 2. -/
def m8 : Machine :=
  { M := 8, B := 2, k := 3, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 4, B = 1, k = 3, c = 3 (a sort constant above 2). -/
def m4 : Machine :=
  { M := 4, B := 1, k := 3, c := 3,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- M = 12, B = 2, k = 2, c = 2: memory larger than a merge needs ((k + 1)·B = 6). -/
def m12 : Machine :=
  { M := 12, B := 2, k := 2, c := 2,
    B_pos := by decide, two_le_k := by decide, two_le_c := by decide,
    B_dvd_M := by decide, merge_fits := by decide }

/-- Records `(key, i)` for `i < n`, with `key i`. -/
def records (key : Nat → Nat) (n : Nat) : List (Nat × Nat) :=
  (List.range n).map fun i => (key i, i)

/-- Key patterns: all equal, three keys, many keys, descending. -/
def keyings (n : Nat) : List (Nat → Nat) :=
  [fun _ => 7, fun i => (i * 7 + 3) % 3, fun i => (i * 7 + 3) % 50, fun i => n - i]

/-- Equal keys keep their input order: consecutive records are ordered by (key, index). -/
def stableOrder (l : List (Nat × Nat)) : Bool :=
  (l.zip l.tail).all fun (a, b) => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Run formation plus one pass per merge level. -/
def passes (P : Machine) (n : Nat) : Nat := 1 + Nat.clog P.k (n ⌈/⌉ P.M)

/-- All the checks above, for `sortBy Prod.fst` on `l`. -/
def sortOk (P : Machine) (l : List (Nat × Nat)) : Bool :=
  let n := l.length
  match (do
      let ⟨s, _⟩ ← DevStream.ofList (P := P) l
      let ⟨t, _⟩ ← DevStream.sortBy Prod.fst s
      pure t).measure with
  | (.ok t, st) =>
    let blocks := (n ⌈/⌉ P.B) * passes P n
    t.toList == l.mergeSort (fun a b => decide (a.1 ≤ b.1)) && stableOrder t.toList &&
      t.length == n && t.wellFormed &&
      st.reads == blocks && st.writes == blocks &&
      st.reads + st.writes ≤ P.sort n && (P.c != 2 || st.reads + st.writes == P.sort n) &&
      st.held == 0 && st.peak == min n P.M
  | (.error _, _) => false

/-- `sortOk` for every length below `bound` and every key pattern. -/
def allSortOk (P : Machine) (bound : Nat) : Bool :=
  (List.range bound).all fun n => (keyings n).all fun key => sortOk P (records key n)

-- Up to 60 records: up to 10 runs on `m6` (4 merge levels), 8 on `m8` (2 levels).
#guard allSortOk m6 61
#guard allSortOk m9 61
#guard allSortOk m8 61
#guard allSortOk m4 61
#guard allSortOk m12 61

-- The level counts the bound reaches: n = 60 needs 4 merge levels on `m6` and 2 on `m8`.
#guard passes m6 60 == 5 && passes m8 60 == 3 && passes m4 60 == 4

-- A sort with more than one run reads every block of the input more than once.
#guard match (do
    let ⟨s, _⟩ ← DevStream.ofList (P := m6) (records (· % 3) 30)
    let ⟨t, _⟩ ← DevStream.sortBy Prod.fst s
    pure t).measure with
  | (.ok _, st) => st.reads == 15 * 4 && st.writes == 15 * 4
  | (.error _, _) => false
