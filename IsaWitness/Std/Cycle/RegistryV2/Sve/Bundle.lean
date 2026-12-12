/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Programs
public import IsaWitness.Std.Cycle.RegistryV2.Sve.CntbProgram
public import IsaWitness.Std.Cycle.RegistryV2.Sve.DupProgram
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueProgram
public import IsaWitness.Std.Cycle.RegistryV2.Sve.WhileloProgram
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBrProgram
public import IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBiProgram
public import IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBrProgram

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Sve

/-- The stage-one programs, independent of policy and proof provider. -/
noncomputable def bundle : Programs where
  cntb := cntbProgram
  dup := dupProgram
  ptrue := ptrueProgram
  whilelo := whileloProgram
  ld1bBi := ld1bBiProgram
  ld1bBr := ld1bBrProgram
  st1bBi := st1bBiProgram
  st1bBr := st1bBrProgram

end Sve

end
end IsaWitness.Std.RegistryV2
