/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVERun
public import IsaWitness.Std.Cycle.RegistryV2.Model.RunCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg0Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg1Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg2Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg3Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg4Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg5Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg6Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg7Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg8Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg9Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg10Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg11Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg12Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg13Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg14Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg15Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg16Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg17Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg18Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg19Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg20Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg21Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg22Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg23Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg24Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg25Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg26Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg27Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg28Eq
public import ArmFull.Fn.M1547

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem sve_correct (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) :
    __DecodeA64_SVE (real := real) pc w = sveRun real w := by
  change chain (__DecodeA64_SVE__seg28 pc w) [
    __DecodeA64_SVE__seg0 (real := real) pc w,
    __DecodeA64_SVE__seg1 (real := real) pc w,
    __DecodeA64_SVE__seg2 (real := real) pc w,
    __DecodeA64_SVE__seg3 (real := real) pc w,
    __DecodeA64_SVE__seg4 (real := real) pc w,
    __DecodeA64_SVE__seg5 pc w,
    __DecodeA64_SVE__seg6 pc w,
    __DecodeA64_SVE__seg7 pc w,
    __DecodeA64_SVE__seg8 pc w,
    __DecodeA64_SVE__seg9 pc w,
    __DecodeA64_SVE__seg10 (real := real) pc w,
    __DecodeA64_SVE__seg11 pc w,
    __DecodeA64_SVE__seg12 pc w,
    __DecodeA64_SVE__seg13 pc w,
    __DecodeA64_SVE__seg14 pc w,
    __DecodeA64_SVE__seg15 pc w,
    __DecodeA64_SVE__seg16 pc w,
    __DecodeA64_SVE__seg17 (real := real) pc w,
    __DecodeA64_SVE__seg18 pc w,
    __DecodeA64_SVE__seg19 pc w,
    __DecodeA64_SVE__seg20 pc w,
    __DecodeA64_SVE__seg21 pc w,
    __DecodeA64_SVE__seg22 pc w,
    __DecodeA64_SVE__seg23 pc w,
    __DecodeA64_SVE__seg24 pc w,
    __DecodeA64_SVE__seg25 pc w,
    __DecodeA64_SVE__seg26 pc w,
    __DecodeA64_SVE__seg27 pc w] = _
  simp only [sVESeg0_eq,
    sVESeg1_eq,
    sVESeg2_eq,
    sVESeg3_eq,
    sVESeg4_eq,
    sVESeg5_eq,
    sVESeg6_eq,
    sVESeg7_eq,
    sVESeg8_eq,
    sVESeg9_eq,
    sVESeg10_eq,
    sVESeg11_eq,
    sVESeg12_eq,
    sVESeg13_eq,
    sVESeg14_eq,
    sVESeg15_eq,
    sVESeg16_eq,
    sVESeg17_eq,
    sVESeg18_eq,
    sVESeg19_eq,
    sVESeg20_eq,
    sVESeg21_eq,
    sVESeg22_eq,
    sVESeg23_eq,
    sVESeg24_eq,
    sVESeg25_eq,
    sVESeg26_eq,
    sVESeg27_eq,
    sVESeg28_eq, run_correct]
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
