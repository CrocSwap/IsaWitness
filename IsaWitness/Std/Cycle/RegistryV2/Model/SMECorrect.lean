/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMERun
public import IsaWitness.Std.Cycle.RegistryV2.Model.RunCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg0Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg1Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg2Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg3Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg4Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg5Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg6Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg7Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg8Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg9Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg10Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg11Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg12Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg13Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg14Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg15Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg16Eq
public import ArmFull.Fn.M1546

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem sme_correct (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) :
    __DecodeA64_SME (real := real) pc w = smeRun real w := by
  change chain (__DecodeA64_SME__seg16 (real := real) pc w) [
    __DecodeA64_SME__seg0 pc w,
    __DecodeA64_SME__seg1 (real := real) pc w,
    __DecodeA64_SME__seg2 pc w,
    __DecodeA64_SME__seg3 pc w,
    __DecodeA64_SME__seg4 pc w,
    __DecodeA64_SME__seg5 (real := real) pc w,
    __DecodeA64_SME__seg6 (real := real) pc w,
    __DecodeA64_SME__seg7 (real := real) pc w,
    __DecodeA64_SME__seg8 (real := real) pc w,
    __DecodeA64_SME__seg9 pc w,
    __DecodeA64_SME__seg10 pc w,
    __DecodeA64_SME__seg11 pc w,
    __DecodeA64_SME__seg12 pc w,
    __DecodeA64_SME__seg13 pc w,
    __DecodeA64_SME__seg14 pc w,
    __DecodeA64_SME__seg15 (real := real) pc w] = _
  simp only [sMESeg0_eq,
    sMESeg1_eq,
    sMESeg2_eq,
    sMESeg3_eq,
    sMESeg4_eq,
    sMESeg5_eq,
    sMESeg6_eq,
    sMESeg7_eq,
    sMESeg8_eq,
    sMESeg9_eq,
    sMESeg10_eq,
    sMESeg11_eq,
    sMESeg12_eq,
    sMESeg13_eq,
    sMESeg14_eq,
    sMESeg15_eq,
    sMESeg16_eq, run_correct]
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
