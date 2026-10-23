module

import ExtCC.Stream

/-!
# Tests: `DiskStream` from outside its file

`DiskStream`'s internals should be unreachable outside `ExtCC/Stream.lean`. Since
algorithm code is generic (see `ExtCCTest/ExtMem.lean`), this is hygiene rather than the
main protection, but it keeps other files (tests, the device instance) honest.
Each `#guard_msgs` pins the error Lean reports.
-/

open ExtCC

/-! ## Spec lemmas are usable -/

#guard_msgs in
example (s : DiskStream Nat) : s.length = s.contents.length := by simp

/-! ## Reading or forging a stream fails -/

/-- error: Unknown constant `_private.ExtCC.Stream.0.ExtCC.DiskStream.data` -/
#guard_msgs in
def readField (s : DiskStream Nat) : List Nat := s.data

/-- error: Unknown constant `_private.ExtCC.Stream.0.ExtCC.DiskStream.data` -/
#guard_msgs in
def readProj (s : DiskStream Nat) : List Nat := s.1

/-- error: Invalid `⟨...⟩` notation: Constructor for `ExtCC.DiskStream` is marked as private -/
#guard_msgs in
def readMatch (s : DiskStream Nat) : List Nat := match s with | ⟨l⟩ => l

/-- error: Invalid `⟨...⟩` notation: Constructor for `ExtCC.DiskStream` is marked as private -/
#guard_msgs in
def forge (l : List Nat) : DiskStream Nat := ⟨l⟩

/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'DiskStream.contents', which is 'noncomputable'
-/
#guard_msgs in
def readContents (s : DiskStream Nat) : List Nat := s.contents

/--
error: Tactic `unfold` failed to unfold `DiskStream.contents` in
  s.contents = s.contents.reverse.reverse
-/
#guard_msgs in
example (s : DiskStream Nat) : s.contents = s.contents.reverse.reverse := by
  unfold DiskStream.contents; simp

/--
error: code generator does not support recursor `ExtCC.DiskStream.rec` yet, consider using 'match ... with' and/or structural recursion
-/
#guard_msgs in
def readRec (s : DiskStream Nat) : List Nat := DiskStream.rec (fun l => l) s

/-! ## Known hole

`casesOn` stays public and compiles, so this reads the list for free. Harmless for
algorithm code, which is generic and never sees `DiskStream`. This test documents the
hole: if it starts failing, the hole has closed and the docstring in `Stream.lean` should
be updated. -/

#guard_msgs in
def readCasesOn (s : DiskStream Nat) : List Nat := DiskStream.casesOn s (fun l => l)
