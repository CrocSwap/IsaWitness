/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Group

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

/-- Group choice before checking any individual instruction. The word is
the only routing input at this level. -/
def select (w : BitVec 32) : Group :=
  if (w.extractLsb' 31 1 == 0#1 && w.extractLsb' 25 4 == 0#4) then .reserved
  else if (w.extractLsb' 31 1 == 1#1 && w.extractLsb' 25 4 == 0#4) then .sme
  else if w.extractLsb' 25 4 == 1#4 then .unallocated1
  else if w.extractLsb' 25 4 == 2#4 then .sve
  else if w.extractLsb' 25 4 == 3#4 then .unallocated2
  else if w.extractLsb' 26 3 == 4#3 then .dataProcImm
  else if w.extractLsb' 26 3 == 5#3 then .branchExcSys
  else if (w.extractLsb' 27 1 == 1#1 && w.extractLsb' 25 1 == 0#1) then .loadStore
  else if w.extractLsb' 25 3 == 5#3 then .dataProcReg
  else .dataProcFPSIMD

end
end IsaWitness.Std.Cycle.RegistryV2.Model
