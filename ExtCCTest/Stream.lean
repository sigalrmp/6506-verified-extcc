module

import ExtCC.Stream

/-!
# Tests: `ModelStream` from outside its file

`ModelStream`'s internals should be unreachable outside `ExtCC/Stream.lean`. Since
algorithm code is generic (see `ExtCCTest/ExtMem.lean`), this is hygiene rather than the
main protection, but it keeps other files (tests, the device instance) honest.
Each `#guard_msgs` pins the error Lean reports.
-/

open ExtCC

variable {P : Machine} {C : Costs}

/-! ## Spec lemmas are usable -/

#guard_msgs in
example (s : ModelStream P C Nat) : s.length = s.contents.length := by simp

/-! ## Reading or forging a stream fails -/

/-- error: Unknown constant `_private.ExtCC.Stream.0.ExtCC.ModelStream.data` -/
#guard_msgs in
def readField (s : ModelStream P C Nat) : List Nat := s.data

/-- error: Unknown constant `_private.ExtCC.Stream.0.ExtCC.ModelStream.data` -/
#guard_msgs in
def readProj (s : ModelStream P C Nat) : List Nat := s.1

/-- error: Invalid `⟨...⟩` notation: Constructor for `ExtCC.ModelStream` is marked as private -/
#guard_msgs in
def readMatch (s : ModelStream P C Nat) : List Nat := match s with | ⟨l⟩ => l

/-- error: Invalid `⟨...⟩` notation: Constructor for `ExtCC.ModelStream` is marked as private -/
#guard_msgs in
def forge (l : List Nat) : ModelStream P C Nat := ⟨l⟩

/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'ModelStream.contents', which is 'noncomputable'
-/
#guard_msgs in
def readContents (s : ModelStream P C Nat) : List Nat := s.contents

/--
error: Tactic `unfold` failed to unfold `ModelStream.contents` in
  s.contents = s.contents.reverse.reverse
-/
#guard_msgs in
example (s : ModelStream P C Nat) : s.contents = s.contents.reverse.reverse := by
  unfold ModelStream.contents; simp

/--
error: code generator does not support recursor `ExtCC.ModelStream.rec` yet, consider using 'match ... with' and/or structural recursion
-/
#guard_msgs in
def readRec (s : ModelStream P C Nat) : List Nat := ModelStream.rec (fun l => l) s

/-! ## Known hole

`casesOn` stays public and compiles, so this reads the list for free. Harmless for
algorithm code, which is generic and never sees `ModelStream`. This test documents the
hole: if it starts failing, the hole has closed and the docstring in `Stream.lean` should
be updated. -/

#guard_msgs in
def readCasesOn (s : ModelStream P C Nat) : List Nat := ModelStream.casesOn s (fun l => l)
