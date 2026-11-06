module

import ExtCC.ExtMem
import ExtCC.Laws
import ExtCC.Stream
import Cslib.Algorithms.Lean.TimeM

/-!
# Tests: algorithm code written against `ExtMem`

Positive tests: generic code in the shape the algorithm will use compiles.
Negative tests: generic code cannot read a stream or drop a charge, even when the
concrete stream type and cost monad are in scope. Each `#guard_msgs` pins the error
Lean reports, so these fail loudly if a leak ever starts compiling.
-/

open ExtCC

/-! ## Generic code compiles -/

#guard_msgs in
def bumpAndDrop {m S} [Monad m] [ExtMem m S] (s : S Nat) : m (S Nat) := do
  let ⟨t, _⟩ ← ExtMem.filterMap (fun x => if x + 1 > 2 then some (x + 1) else none) s
  pure t

-- The base-case shape: `load` is only callable with a proof that the stream fits.
#guard_msgs in
def baseCaseShape {m S} [Monad m] [ExtMem m S] (s : S Nat) : m (S Nat) := do
  if h : ExtMem.length s ≤ ExtMem.memSize S then
    let ⟨l, _⟩ ← ExtMem.load s h
    let ⟨t, _⟩ ← ExtMem.store l.reverse
    pure t
  else
    pure s

/-! ## Generic code cannot read a stream or drop a charge -/

-- `ModelStream`'s `casesOn` (the known hole in `Stream.lean`) doesn't apply to an
-- abstract stream.
/--
error: Application type mismatch: The argument
  s
has type
  S ℕ
but is expected to have type
  ModelStream P C ℕ
in the application
  ModelStream.casesOn s
-/
#guard_msgs in
def leakCases {m S} [Monad m] [ExtMem m S] (P : Machine) (C : Costs) (s : S Nat) :
    List Nat :=
  ModelStream.casesOn (P := P) (C := C) (α := Nat) s (fun l => l)

-- `TimeM.ret` (which would return the result and discard its cost) doesn't apply to an
-- abstract monad.
/--
error: Application type mismatch: The argument
  ExtMem.filterMap some s
has type
  m { t // ExtMem.length t ≤ ExtMem.length s }
but is expected to have type
  Cslib.Algorithms.Lean.TimeM ?m.4 ?m.5
in the application
  Cslib.Algorithms.Lean.TimeM.ret (ExtMem.filterMap some s)
-/
#guard_msgs in
def leakRet {m S} [Monad m] [ExtMem m S] (s : S Nat) : S Nat :=
  (Cslib.Algorithms.Lean.TimeM.ret (ExtMem.filterMap some s)).1

-- `MonadResult.result` (the proofs' way to read a value, ignoring cost) needs a
-- `MonadResult m` instance, which generic algorithm code does not have in scope.
/--
error: failed to synthesize instance of type class
  MonadResult m

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
def leakResult {m S} [Monad m] [ExtMem m S] (s : S Nat) : S Nat :=
  (MonadResult.result (ExtMem.filterMap some s)).1

/-! ## Size facts make generic recursion terminate

CC's recursion shape: split, recurse on both halves, stop once the stream fits. Lean
accepts `termination_by` on the length because `split` returns the halves' lengths and
`memSize_pos` rules out a 1-record stream that doesn't fit. -/

#guard_msgs in
def halveToFit {m S} [Monad m] [ExtMem m S] (s : S Nat) : m (S Nat) := do
  if _h : ExtMem.length s ≤ ExtMem.memSize S then
    pure s
  else
    let ⟨p, _hp⟩ ← ExtMem.split s
    let t₁ ← halveToFit p.1
    let t₂ ← halveToFit p.2
    let ⟨u, _⟩ ← ExtMem.append t₁ t₂
    pure u
termination_by ExtMem.length s
decreasing_by
  all_goals have := ExtMem.memSize_pos (S := S); omega

/-! ## `mergeJoin` only accepts streams that `sortBy` produced

Generic code can't prove `isSortedBy`: the only proofs come from `sortBy`. So forgetting
a sort, or joining on a different key or stream than the one sorted, doesn't compile. -/

-- Relabel the second component of each edge in `I` by its parent in `F`, if any.
def relabelSnd (u : Nat × Nat) : Option (Nat × Nat) → Nat × Nat
  | some (p, _) => (u.1, p)
  | none => u

-- Accepted: both inputs are sorted by the join keys first (the shape of RL, Section 3.2).
#guard_msgs in
def relabelShape {m S} [Monad m] [ExtMem m S] (F I : S (Nat × Nat)) : m (S (Nat × Nat)) := do
  let ⟨F', hF, _⟩ ← ExtMem.sortBy Prod.snd F
  let ⟨I', hI, _⟩ ← ExtMem.sortBy Prod.snd I
  let ⟨out, _⟩ ← ExtMem.mergeJoin Prod.snd Prod.snd relabelSnd I' F' hI hF
  pure out

-- Rejected: `I` was never sorted, and nothing can fill the proof slot.
/--
error: don't know how to synthesize placeholder for argument `ha`
context:
m S : Type → Type
inst✝¹ : Monad m
inst✝ : ExtMem m S
F I F' : S (ℕ × ℕ)
hF : ExtMem.isSortedBy Prod.snd F'
right✝ : ExtMem.length F' = ExtMem.length F
⊢ ExtMem.isSortedBy Prod.snd I
-/
#guard_msgs in
def joinUnsorted {m S} [Monad m] [ExtMem m S] (F I : S (Nat × Nat)) : m (S (Nat × Nat)) := do
  let ⟨F', hF, _⟩ ← ExtMem.sortBy Prod.snd F
  let ⟨out, _⟩ ← ExtMem.mergeJoin Prod.snd Prod.snd relabelSnd I F' _ hF
  pure out

-- Rejected: a proof about one stream doesn't fit a slot about another.
/--
error: Application type mismatch: The argument
  hF
has type
  ExtMem.isSortedBy Prod.snd F'
but is expected to have type
  ExtMem.isSortedBy Prod.snd I
in the application
  ExtMem.mergeJoin Prod.snd Prod.snd relabelSnd I F' hF
-/
#guard_msgs in
def joinWrongStream {m S} [Monad m] [ExtMem m S] (F I : S (Nat × Nat)) : m (S (Nat × Nat)) := do
  let ⟨F', hF, _⟩ ← ExtMem.sortBy Prod.snd F
  let ⟨out, _⟩ ← ExtMem.mergeJoin Prod.snd Prod.snd relabelSnd I F' hF hF
  pure out

-- Rejected: sorted by the first component, joined on the second.
/--
error: Application type mismatch: The argument
  hI
has type
  ExtMem.isSortedBy Prod.fst I'
but is expected to have type
  ExtMem.isSortedBy Prod.snd I'
in the application
  ExtMem.mergeJoin Prod.snd Prod.snd relabelSnd I' F' hI
-/
#guard_msgs in
def joinWrongKey {m S} [Monad m] [ExtMem m S] (F I : S (Nat × Nat)) : m (S (Nat × Nat)) := do
  let ⟨F', hF, _⟩ ← ExtMem.sortBy Prod.snd F
  let ⟨I', hI, _⟩ ← ExtMem.sortBy Prod.fst I
  let ⟨out, _⟩ ← ExtMem.mergeJoin Prod.snd Prod.snd relabelSnd I' F' hI hF
  pure out
