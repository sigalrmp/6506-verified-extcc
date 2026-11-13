module

public import ExtCC.Device
public import ExtCC.ExtMem

/-!
# The simulated block device as an `ExtMem` instance

Algorithm code (`cc`) runs on the device through this instance. Each operation is the
`DevStream` operation of the same name in `ExtCC/Device.lean`.
-/

public section

namespace ExtCC

/-- The device as an `ExtMem` instance. `isSortedBy` is `True`: generic code still has to
call `sortBy` before `mergeJoin`, but that the device's sort really sorts is tested, not
proved. -/
instance instExtMemDevice {P : Machine} : ExtMem DevM (DevStream P) where
  memSize := P.M
  memSize_pos := P.M_pos
  length s := s.length
  isSortedBy _ _ := True
  sortBy key s := do
    let ⟨t, h⟩ ← DevStream.sortBy key s
    pure ⟨t, trivial, h⟩
  filterMap := DevStream.filterMap
  split := DevStream.split
  append := DevStream.append
  mergeJoin keyA keyB f as bs _ _ := DevStream.mergeJoin keyA keyB f as bs
  load := DevStream.load
  store := DevStream.store

end ExtCC
