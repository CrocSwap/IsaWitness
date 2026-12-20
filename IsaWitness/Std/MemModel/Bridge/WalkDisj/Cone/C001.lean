/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Gen
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Cone.C000
/-! `WalkDisj.Gen.f : TTWWriteReadLog (f ...)` for positions 1000 <= i < 2000 of the callee-first
call order of `ArmFull.Functions.__TopLevel` (D2702 1c(i)). -/

set_option Elab.async false
set_option maxRecDepth 100000

#wr_direct_range ArmFull.Functions.__TopLevel 1000 1099

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Gen.ArmFull.Functions
/-- The one hand lemma (D2702 1c(i)) plugged in at position 1099 of `__TopLevel`. -/
public theorem AArch64_MemSwapTableDesc {k_N : Nat}
    (fault_in : _root_.ArmFull.FaultRecord) (prev_desc new_desc : BitVec k_N) (ee : BitVec 1)
    (descaccess : _root_.ArmFull.AccessDescriptor) (descpaddr : _root_.ArmFull.AddressDescriptor)
    (translation_info : _root_.ArmFull.TranslationInfo) :
    IsaWitness.Std.MemModel.Bridge.WalkDisj.TTWWriteReadLog
      (_root_.ArmFull.Functions.AArch64_MemSwapTableDesc fault_in prev_desc new_desc ee
        descaccess descpaddr translation_info) :=
  IsaWitness.Std.MemModel.Bridge.WalkDisj.memSwapTableDesc_ttwWriteRead
    fault_in prev_desc new_desc ee descaccess descpaddr translation_info
    (HaveRME ())
    (GranuleProtectionCheck descpaddr descaccess)
    (fun n => __UNKNOWN_bits n)
    (fun ms iw sz flt => HandleExternalTTWAbort ms iw descpaddr descaccess sz flt)
    (fun off => __ReadGIC off)
    (fun off d => __WriteGIC off d)
    (fun l => undefined_PhysMemRetStatus l ())
end IsaWitness.Std.MemModel.Bridge.WalkDisj.Gen.ArmFull.Functions

#wr_direct_range ArmFull.Functions.__TopLevel 1100 2000
