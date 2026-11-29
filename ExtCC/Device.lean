module

public import ExtCC.Cost

/-!
# The simulated block device

`DevStream P α` is a stream on a simulated block device for machine `P`: an array of
blocks of `P.B` records of type `α`, all full except a nonempty last one (`WellFormed`).
Its `ExtMem` instance, which runs algorithm code on it, is in `ExtCC/Device/Instance.lean`.
It is for benchmarks and is not proved lawful; its tests check it against the laws in
`ExtCC/Laws.lean` and the charges in `ExtCC/Cost.lean`.

`DevM` runs device code and counts block reads and writes, the records held in device
buffers with their peak, and the blocks a merge-join skipped (`DevStats`). Only the
private helpers `readRaw`, `writeBlock`, `Writer.push`, `Writer.close`, `hold`/`release`,
and `mergeJoinBlocks` update the counts, and every operation reads and writes stream data
only through them, one block at a time. `peak` counts records in device buffers only;
lists returned by `load` or passed to `store`, the base case's in-memory work, and the
sorted copy that run formation makes of its buffer (`writeRun`) are not counted. So for
the sort, `peak` is the memory of an in-place in-memory sort; this implementation holds up
to about 2M records during run formation.

That each operation's output is well formed is not proved: `build` checks it at run time
and throws `DevError.malformed` on failure. Likewise `load`'s exact length
(`DevError.loadLength`).
-/

public section

namespace ExtCC

/-- What a device run has done so far. -/
structure DevStats where
  /-- Blocks read. -/
  reads : Nat := 0
  /-- Blocks written. -/
  writes : Nat := 0
  /-- Records currently held in device buffers (blocks read in, writer buffers, sort
  runs). -/
  held : Nat := 0
  /-- The largest `held` has been. -/
  peak : Nat := 0
  /-- Blocks of a merge-join's `bs` input that were never read, because `as` was used up
  (or empty) first. Not transfers: the charge pays for a full scan of `bs`, and this
  records how much of it the device didn't do. -/
  skips : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- A failed runtime check on the device. -/
inductive DevError where
  /-- Operation `op` built blocks with these sizes, which are not a well-formed stream of
  `len` records. -/
  | malformed (op : String) (len : Nat) (blockSizes : List Nat)
  /-- `load` read `got` records from a stream of length `len`. -/
  | loadLength (len got : Nat)
  /-- Releasing `released` records while only `held` are held (a bookkeeping error). -/
  | overRelease (held released : Nat)
deriving Repr, DecidableEq

/-- Device computations: they count block transfers and buffered records, and may throw a
`DevError`. -/
abbrev DevM := EStateM DevError DevStats

/-- Run a device computation from zero counts: its result (or error) and the counts. -/
def DevM.measure {α : Type} (x : DevM α) : Except DevError α × DevStats :=
  match x.run {} with
  | .ok a s => (.ok a, s)
  | .error e s => (.error e, s)

/-- `blocks` hold `n` records in blocks of `P.B`: there are `⌈n/B⌉` blocks, and block `i`
holds `min B (n − B·i)` records, so all are full but a nonempty last one.
Exposed for the `Decidable` instance. -/
@[expose] def WellFormed (P : Machine) {α : Type} (blocks : Array (Array α)) (n : Nat) : Prop :=
  blocks.size = n ⌈/⌉ P.B ∧ ∀ i (h : i < blocks.size), blocks[i].size = min P.B (n - P.B * i)

instance {P : Machine} {α : Type} (blocks : Array (Array α)) (n : Nat) :
    Decidable (WellFormed P blocks n) := by
  unfold WellFormed; infer_instance

/-- No blocks hold no records. -/
theorem wellFormed_empty {P : Machine} {α : Type} : WellFormed P (#[] : Array (Array α)) 0 := by
  refine ⟨?_, fun i h => absurd h (by simp)⟩
  simp

/-- One step of the block structure: n > 0 records take one more block than n − B. -/
private theorem ceilDiv_sub {B n : Nat} (hB : 0 < B) (hn : 0 < n) :
    n ⌈/⌉ B = (n - B) ⌈/⌉ B + 1 := by
  simp only [Nat.ceilDiv_eq_add_pred_div]
  by_cases h : B ≤ n
  · have : n + B - 1 = (n - 1) + B := by omega
    rw [this, Nat.add_div_right _ hB]
    congr 2; omega
  · have h1 : (n + B - 1) / B = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h2 : (n - B + B - 1) / B = 0 := Nat.div_eq_of_lt (by omega)
    omega

/-- Block sizes with the shape `WellFormed` describes sum to `n`. By induction on `n`: the
first block holds `min B n`, and the rest have the shape for `n − B`. -/
private theorem sum_of_shape {B : Nat} (hB : 0 < B) :
    ∀ (n : Nat) (L : List Nat), L.length = n ⌈/⌉ B →
      (∀ i (h : i < L.length), L[i] = min B (n - B * i)) → L.sum = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hlen hsize
    cases L with
    | nil =>
      simp only [List.length_nil, Nat.ceilDiv_eq_add_pred_div] at hlen
      have := (Nat.div_eq_zero_iff_lt hB).mp hlen.symm
      simp; omega
    | cons x L =>
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp at hlen
        · exact h
      have hx : x = min B n := by
        have h0 := hsize 0 (by simp)
        rwa [List.getElem_cons_zero, Nat.mul_zero, Nat.sub_zero] at h0
      have hlen' : L.length = (n - B) ⌈/⌉ B := by
        simp only [List.length_cons] at hlen; rw [ceilDiv_sub hB hn] at hlen; omega
      have hsize' : ∀ i (h : i < L.length), L[i] = min B (n - B - B * i) := by
        intro i h
        have := hsize (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [this, Nat.mul_succ, Nat.add_comm, Nat.sub_sub]
      have := ih (n - B) (by omega) L hlen' hsize'
      simp only [List.sum_cons]; omega

/-- A well-formed array of blocks holds `n` records in all. -/
theorem WellFormed.sum_size {P : Machine} {α : Type} {blocks : Array (Array α)} {n : Nat}
    (h : WellFormed P blocks n) : (blocks.toList.map Array.size).sum = n := by
  refine sum_of_shape P.B_pos n _ (by simpa using h.1) fun i hi => ?_
  simp only [List.getElem_map, Array.getElem_toList]
  exact h.2 i (by simpa using hi)

/-- A stream on the device of machine `P`. The constructor and fields are private: other
code makes and reads device streams only through the operations in this file. -/
structure DevStream (P : Machine) (α : Type) where
  private mk ::
  private blocks : Array (Array α)
  private len : Nat
  private wf : WellFormed P blocks len

namespace DevStream

variable {P : Machine} {α β : Type}

/-- The number of records. Free (metadata). -/
def length (s : DevStream P α) : Nat := s.len

/-- Decides `WellFormed` on the stream's blocks. -/
def wellFormed (s : DevStream P α) : Bool := decide (WellFormed P s.blocks s.len)

/-- `wellFormed` always holds, by `wf`. -/
theorem wellFormed_eq_true (s : DevStream P α) : s.wellFormed = true := decide_eq_true s.wf

/-- The empty stream. -/
def empty : DevStream P α := ⟨#[], 0, wellFormed_empty⟩

/-- The stream with these blocks and length, if `WellFormed` holds (decided at run time);
otherwise throws `DevError.malformed`. Every stream is built here. -/
private def build (op : String) (blocks : Array (Array α)) (n : Nat) :
    DevM {t : DevStream P α // t.length = n} :=
  if h : WellFormed P blocks n then pure ⟨⟨blocks, n, h⟩, rfl⟩
  else throw (.malformed op n (blocks.toList.map Array.size))

/-- `n` more records are held in device buffers. -/
private def hold (n : Nat) : DevM Unit :=
  modify fun st => { st with held := st.held + n, peak := max st.peak (st.held + n) }

/-- `n` records are no longer held. Throws `DevError.overRelease` if fewer are held. -/
private def release (n : Nat) : DevM Unit := do
  let st ← get
  if n ≤ st.held then set { st with held := st.held - n }
  else throw (.overRelease st.held n)

/-- Read block `i` of `blocks` into memory: one read, and the block is held until the
caller releases it. -/
private def readRaw (blocks : Array (Array α)) (i : Nat) (h : i < blocks.size) :
    DevM (Array α) := do
  modify fun st => { st with reads := st.reads + 1 }
  let blk := blocks[i]
  hold blk.size
  pure blk

/-- Read block `i` of `s` (see `readRaw`). -/
private def readBlock (s : DevStream P α) (i : Nat) (h : i < s.blocks.size) :
    DevM (Array α) :=
  readRaw s.blocks i h

/-- A stream being written: the blocks written, the current block (in memory until it
fills), and the number of records pushed. -/
private structure Writer (α : Type) where
  done : Array (Array α)
  buf : Array α
  count : Nat

private def Writer.empty (B : Nat) : Writer α := ⟨#[], Array.mkEmpty B, 0⟩

/-- Write a block, counting one write. -/
private def writeBlock (done : Array (Array α)) (blk : Array α) : DevM (Array (Array α)) := do
  modify fun st => { st with writes := st.writes + 1 }
  pure (done.push blk)

/-- Copy a record into the current block (held); once it holds `B` records, write and
release it. -/
private def Writer.push (B : Nat) (w : Writer α) (a : α) : DevM (Writer α) := do
  let ⟨done, buf, count⟩ := w
  hold 1
  let buf := buf.push a
  if buf.size < B then
    pure ⟨done, buf, count + 1⟩
  else
    let done ← writeBlock done buf
    release buf.size
    pure ⟨done, Array.mkEmpty B, count + 1⟩

/-- Write and release the last, partial block if there is one; return all the blocks. -/
private def Writer.close (w : Writer α) : DevM (Array (Array α)) := do
  let ⟨done, buf, _⟩ := w
  if buf.size == 0 then pure done
  else
    let done ← writeBlock done buf
    release buf.size
    pure done

/-! ### The operations' loops

Each reads every block of its inputs once, releasing it when done, and writes each output
through a `Writer`: ⌈n/B⌉ transfers per stream of n records, the operation's charge in
`ExtCC/Cost.lean`. In memory: one input block and one block per output. -/

/-- The blocks of the records kept, and how many were kept. -/
private def filterMapBlocks (f : α → Option β) (s : DevStream P α) :
    DevM (Array (Array β) × Nat) := do
  let mut w := Writer.empty P.B
  for h : i in [0:s.blocks.size] do
    let blk ← readBlock s i h.upper
    for a in blk do
      if let some b := f a then
        w ← w.push P.B b
    release blk.size
  let n := w.count
  let blocks ← w.close
  pure (blocks, n)

/-- The blocks of the first `⌊n/2⌋` records, and of the rest. -/
private def splitBlocks (s : DevStream P α) : DevM (Array (Array α) × Array (Array α)) := do
  let half := s.len / 2
  let mut w₁ := Writer.empty P.B
  let mut w₂ := Writer.empty P.B
  for h : i in [0:s.blocks.size] do
    let blk ← readBlock s i h.upper
    for a in blk do
      if w₁.count < half then
        w₁ ← w₁.push P.B a
      else
        w₂ ← w₂.push P.B a
    release blk.size
  let b₁ ← w₁.close
  let b₂ ← w₂.close
  pure (b₁, b₂)

private def appendBlocks (s t : DevStream P α) : DevM (Array (Array α)) := do
  let mut w := Writer.empty P.B
  for h : i in [0:s.blocks.size] do
    let blk ← readBlock s i h.upper
    for a in blk do
      w ← w.push P.B a
    release blk.size
  for h : i in [0:t.blocks.size] do
    let blk ← readBlock t i h.upper
    for a in blk do
      w ← w.push P.B a
    release blk.size
  w.close

private def storeBlocks (l : List α) : DevM (Array (Array α)) := do
  let mut w := Writer.empty (α := α) P.B
  for a in l do
    w ← w.push P.B a
  w.close

/-! ### External merge sort

Run formation reads `M` records at a time (`M/B` blocks), sorts them in memory with a
stable sort and writes them as a run. Each merge pass then merges up to `k` runs at a
time, holding one block per input run and one output block, and breaks ties in favour
of the earlier run, so the sort stays stable. Passes repeat until one run is left; a
group of one run is copied, so every pass reads and writes every block. A run is an
array of blocks; every run but the last holds a multiple of `M` records, so runs stay
block-aligned (`B ∣ M`). -/

/-- Sort the records in memory (stable) and write them as a run, `B` at a time, straight
from the buffer; then release the buffer. -/
private def writeRun (key : α → Nat) (buf : Array α) : DevM (Array (Array α)) := do
  let sorted := (buf.toList.mergeSort fun a b => decide (key a ≤ key b)).toArray
  let mut run : Array (Array α) := #[]
  for j in [0:sorted.size ⌈/⌉ P.B] do
    run ← writeBlock run (sorted.extract (j * P.B) ((j + 1) * P.B))
  release buf.size
  pure run

/-- Run formation: the stream as sorted runs of `M` records (the last may be shorter). -/
private def formRuns (key : α → Nat) (s : DevStream P α) :
    DevM (Array (Array (Array α))) := do
  let mut runs : Array (Array (Array α)) := #[]
  let mut buf : Array α := Array.mkEmpty P.M
  for h : i in [0:s.blocks.size] do
    let blk ← readBlock s i h.upper
    buf := buf ++ blk
    if P.M ≤ buf.size then
      runs := runs.push (← writeRun (P := P) key buf)
      buf := Array.mkEmpty P.M
  if buf.size != 0 then
    runs := runs.push (← writeRun (P := P) key buf)
  pure runs

/-- One input run of a merge: its blocks, the next block to read, and the current block
(held) with the position of its next record. -/
private structure RunReader (α : Type) where
  run : Array (Array α)
  next : Nat
  blk : Array α
  pos : Nat

/-- The next record of a reader, if it has one in memory. -/
private def RunReader.head? (r : RunReader α) : Option α := r.blk[r.pos]?

/-- Advance a reader past its head; when its block is used up, release it and read the
run's next block. -/
private def RunReader.advance (r : RunReader α) : DevM (RunReader α) := do
  let r := { r with pos := r.pos + 1 }
  if r.pos < r.blk.size then pure r
  else
    release r.blk.size
    if h : r.next < r.run.size then
      let blk ← readRaw r.run r.next h
      pure ⟨r.run, r.next + 1, blk, 0⟩
    else
      pure ⟨r.run, r.next, #[], 0⟩

/-- The index of the reader whose head has the smallest key; on equal keys, the earliest
reader. -/
private def bestReader (key : α → Nat) (rs : Array (RunReader α)) :
    Option (Fin rs.size) := Id.run do
  let mut best : Option (Fin rs.size × Nat) := none
  for h : j in [0:rs.size] do
    if let some a := rs[j].head? then
      match best with
      | none => best := some (⟨j, h.upper⟩, key a)
      | some (_, kb) => if key a < kb then best := some (⟨j, h.upper⟩, key a)
  pure (best.map (·.1))

/-- Merge up to `k` runs (in order) into one run. -/
private def mergeGroup (key : α → Nat) (group : Array (Array (Array α))) :
    DevM (Array (Array α)) := do
  let mut rs : Array (RunReader α) := #[]
  let mut total := 0
  for run in group do
    total := total + run.foldl (· + ·.size) 0
    if h : 0 < run.size then
      let blk ← readRaw run 0 h
      rs := rs.push ⟨run, 1, blk, 0⟩
    else
      -- An empty run contributes nothing (`formRuns` never makes one).
      rs := rs.push ⟨run, 0, #[], 0⟩
  let mut w := Writer.empty P.B
  for _ in [0:total] do
    if let some j := bestReader key rs then
      let r := rs[j]
      if let some a := r.head? then
        w ← w.push P.B a
        rs := rs.set j (← r.advance)
  w.close

/-- One merge pass: the runs merged `k` at a time. -/
private def mergePass (key : α → Nat) (runs : Array (Array (Array α))) :
    DevM (Array (Array (Array α))) := do
  let mut out : Array (Array (Array α)) := #[]
  for g in [0:runs.size ⌈/⌉ P.k] do
    out := out.push (← mergeGroup (P := P) key (runs.extract (g * P.k) ((g + 1) * P.k)))
  pure out

/-- The external merge sort's blocks: form runs, then merge until one run is left. -/
private def sortBlocks (key : α → Nat) (s : DevStream P α) : DevM (Array (Array α)) := do
  let mut runs ← formRuns key s
  for _ in [0:runs.size] do
    if 1 < runs.size then
      runs ← mergePass (P := P) key runs
  pure (runs.foldl (· ++ ·) #[])

/-! ### Merge-join -/

/-- Advance `r` past records whose key is below `k` (at most `bound` of them). -/
private def skipBelow {β : Type} (keyB : β → Nat) (k bound : Nat) (r : RunReader β) :
    DevM (RunReader β) := do
  let mut r := r
  for _ in [0:bound] do
    match r.head? with
    | some b => if keyB b < k then r ← r.advance else break
    | none => break
  pure r

/-- One pass over both inputs: each `a` meets the first `b` with `keyB b = keyA a`, if any.
The `bs` side moves only past keys below `keyA a`, and never past a match, so later `a`s
with the same key meet the same `b`. In memory: a block of each input and the output
block. Correct when both inputs are sorted by their keys. -/
private def mergeJoinBlocks {β γ : Type} (keyA : α → Nat) (keyB : β → Nat)
    (f : α → Option β → γ) (as : DevStream P α) (bs : DevStream P β) :
    DevM (Array (Array γ)) := do
  let mut r : RunReader β := ⟨bs.blocks, 0, #[], 0⟩
  if h : 0 < as.blocks.size ∧ 0 < bs.blocks.size then
    let blk ← readRaw bs.blocks 0 h.2
    r := ⟨bs.blocks, 1, blk, 0⟩
  let mut w := Writer.empty P.B
  for h : i in [0:as.blocks.size] do
    let blk ← readBlock as i h.upper
    for a in blk do
      r ← skipBelow keyB (keyA a) bs.len r
      let m := match r.head? with
        | some b => if keyB b == keyA a then some b else none
        | none => none
      w ← w.push P.B (f a m)
    release blk.size
  release r.blk.size
  -- `r.next` blocks of `bs` were read (each once); the rest were skipped.
  modify fun st => { st with skips := st.skips + (bs.blocks.size - r.next) }
  w.close

/-- `l` in blocks of `B` records, the last one partial. Uncharged. -/
private def chunks (B : Nat) (l : List α) : Array (Array α) := Id.run do
  let mut blocks : Array (Array α) := #[]
  let mut buf : Array α := Array.mkEmpty B
  for a in l do
    buf := buf.push a
    if buf.size == B then
      blocks := blocks.push buf
      buf := Array.mkEmpty B
  if buf.size != 0 then
    blocks := blocks.push buf
  pure blocks

/-! ### Operations -/

/-- Map and filter in one pass (`List.filterMap`). The length is capped at the input's for
the size fact; if more records were kept than read, `build` throws. -/
def filterMap (f : α → Option β) (s : DevStream P α) :
    DevM {t : DevStream P β // t.length ≤ s.length} := do
  let (blocks, kept) ← filterMapBlocks f s
  let ⟨t, ht⟩ ← build "filterMap" blocks (min kept s.length)
  pure ⟨t, ht ▸ Nat.min_le_right _ _⟩

/-- The first `⌊n/2⌋` records and the rest, both copied. -/
def split (s : DevStream P α) :
    DevM {p : DevStream P α × DevStream P α //
      p.1.length = s.length / 2 ∧ p.2.length = s.length - s.length / 2} := do
  let (b₁, b₂) ← splitBlocks s
  let ⟨t₁, h₁⟩ ← build "split" b₁ (s.length / 2)
  let ⟨t₂, h₂⟩ ← build "split" b₂ (s.length - s.length / 2)
  pure ⟨(t₁, t₂), h₁, h₂⟩

/-- Concatenation, copied. -/
def append (s t : DevStream P α) :
    DevM {u : DevStream P α // u.length = s.length + t.length} := do
  let blocks ← appendBlocks s t
  build "append" blocks (s.length + t.length)

/-- Stable sort by `key` (`List.mergeSort`), as an external merge sort. -/
def sortBy (key : α → Nat) (s : DevStream P α) :
    DevM {t : DevStream P α // t.length = s.length} := do
  let blocks ← sortBlocks key s
  build "sortBy" blocks s.length

/-- Left outer merge-join, first match (as `ExtMem.mergeJoin`): each `a` of `as` gives
`f a (some b)` for the first `b` of `bs` with `keyB b = keyA a`, or `f a none`. Needs both
inputs sorted by their keys. Reads `bs` only as far as it needs, and counts the blocks of
`bs` it never read in `skips`. -/
def mergeJoin {β γ : Type} (keyA : α → Nat) (keyB : β → Nat) (f : α → Option β → γ)
    (as : DevStream P α) (bs : DevStream P β) :
    DevM {t : DevStream P γ // t.length = as.length} := do
  let blocks ← mergeJoinBlocks keyA keyB f as bs
  build "mergeJoin" blocks as.length

/-- Read a stream that fits in memory into a list. Throws `DevError.loadLength` if the
number of records read is not `length s`. The list belongs to algorithm code and is not
counted in `held`. -/
def load (s : DevStream P α) (_h : s.length ≤ P.M) :
    DevM {l : List α // l.length = s.length} := do
  let mut acc : Array α := Array.mkEmpty s.len
  for h : i in [0:s.blocks.size] do
    let blk ← readBlock s i h.upper
    acc := acc ++ blk
    release blk.size
  if h : acc.size = s.len then
    pure ⟨acc.toList, by simpa [length] using h⟩
  else
    throw (.loadLength s.len acc.size)

/-- Write a list out as a stream. The list belongs to algorithm code and is not counted in
`held`. -/
def store (l : List α) : DevM {s : DevStream P α // s.length = l.length} := do
  let blocks ← storeBlocks (P := P) l
  build "store" blocks l.length

/-! ### Uncharged access, for tests and benchmarks

Algorithm code is generic and never names `DevStream`, so it cannot call these. -/

/-- The stream holding `l`. -/
def ofList (l : List α) : DevM {s : DevStream P α // s.length = l.length} :=
  build "ofList" (chunks P.B l) l.length

/-- The stream's records, in order. -/
def toList (s : DevStream P α) : List α :=
  (s.blocks.foldl (· ++ ·) #[]).toList

/-- The stream with these blocks and length, if well formed (else throws). For testing
`build`'s check. -/
def ofBlocks (blocks : Array (Array α)) (n : Nat) : DevM (DevStream P α) := do
  let ⟨s, _⟩ ← build "ofBlocks" blocks n
  pure s

end DevStream

end ExtCC
