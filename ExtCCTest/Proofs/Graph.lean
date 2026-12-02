module

import ExtCC.Proofs.Graph

/-!
# Tests: edge lists

Axioms pinned for the endpoint and reachability lemmas (incl. `Reach.symm`, `lift`, `mono`,
`label_eq_of_reach`, `root_eq_iff_reach`), and small instances.
-/

open ExtCC

example : 3 ∈ endpoints [(1, 2), (3, 4)] := fst_mem_endpoints (a := (3, 4)) (by simp)
example : 4 ∈ endpoints [(1, 2), (3, 4)] := snd_mem_endpoints (a := (3, 4)) (by simp)

-- A path 1 – 2 – 3 given as (2, 1), (2, 3): 3 is reachable from 1, against the arcs'
-- direction, and so it is an endpoint.
example : Reach [(2, 1), (2, 3)] 1 3 :=
  (reach_of_mem (e := (2, 1)) (by simp)).2.trans (reach_of_mem (e := (2, 3)) (by simp)).1

example : 3 ∈ endpoints [(2, 1), (2, 3)] :=
  mem_endpoints_of_reach
    ((reach_of_mem (e := (2, 1)) (by simp)).2.trans (reach_of_mem (e := (2, 3)) (by simp)).1)
    (by decide)

/-- info: 'ExtCC.mem_endpoints_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mem_endpoints_append

/-- info: 'ExtCC.mem_endpoints_of_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mem_endpoints_of_perm

/-- info: 'ExtCC.mem_endpoints_of_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mem_endpoints_of_reach

/-- The path 1 – 2 – 3 above. -/
theorem reach_path : Reach [(2, 1), (2, 3)] 1 3 :=
  (reach_of_mem (e := (2, 1)) (by simp)).2.trans (reach_of_mem (e := (2, 3)) (by simp)).1

-- The same path read backwards, and inside a larger edge list.
example : Reach [(2, 1), (2, 3)] 3 1 := reach_path.symm
example : Reach [(2, 1), (5, 6), (2, 3)] 1 3 := reach_path.mono (by simp)

/-- info: 'ExtCC.Reach.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Reach.symm

/-- info: 'ExtCC.Reach.lift' does not depend on any axioms -/
#guard_msgs in
#print axioms Reach.lift

/-- info: 'ExtCC.Reach.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Reach.mono

/-- info: 'ExtCC.label_eq_of_reach' does not depend on any axioms -/
#guard_msgs in
#print axioms label_eq_of_reach

/-- info: 'ExtCC.root_eq_iff_reach' does not depend on any axioms -/
#guard_msgs in
#print axioms root_eq_iff_reach
