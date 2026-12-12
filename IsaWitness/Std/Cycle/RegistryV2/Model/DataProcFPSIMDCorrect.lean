/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDRun
public import IsaWitness.Std.Cycle.RegistryV2.Model.RunCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg0Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg1Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg2Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg3Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg4Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg5Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg6Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg7Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg8Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg9Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg10Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg11Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg12Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg13Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg14Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg15Eq
public import ArmFull.Fn.M1547

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem fpSimd_correct (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) :
    __DecodeA64_DataProcFPSIMD (real := real) pc w = fpSimdRun real w := by
  change chain (__DecodeA64_DataProcFPSIMD__seg15 pc w) [
    __DecodeA64_DataProcFPSIMD__seg0 (real := real) pc w,
    __DecodeA64_DataProcFPSIMD__seg1 (real := real) pc w,
    __DecodeA64_DataProcFPSIMD__seg2 (real := real) pc w,
    __DecodeA64_DataProcFPSIMD__seg3 (real := real) pc w,
    __DecodeA64_DataProcFPSIMD__seg4 (real := real) pc w,
    __DecodeA64_DataProcFPSIMD__seg5 (real := real) pc w,
    __DecodeA64_DataProcFPSIMD__seg6 (real := real) pc w,
    __DecodeA64_DataProcFPSIMD__seg7 (real := real) pc w,
    __DecodeA64_DataProcFPSIMD__seg8 (real := real) pc w,
    __DecodeA64_DataProcFPSIMD__seg9 (real := real) pc w,
    __DecodeA64_DataProcFPSIMD__seg10 pc w,
    __DecodeA64_DataProcFPSIMD__seg11 pc w,
    __DecodeA64_DataProcFPSIMD__seg12 pc w,
    __DecodeA64_DataProcFPSIMD__seg13 pc w,
    __DecodeA64_DataProcFPSIMD__seg14 (real := real) pc w] = _
  simp only [dataProcFPSIMDSeg0_eq,
    dataProcFPSIMDSeg1_eq,
    dataProcFPSIMDSeg2_eq,
    dataProcFPSIMDSeg3_eq,
    dataProcFPSIMDSeg4_eq,
    dataProcFPSIMDSeg5_eq,
    dataProcFPSIMDSeg6_eq,
    dataProcFPSIMDSeg7_eq,
    dataProcFPSIMDSeg8_eq,
    dataProcFPSIMDSeg9_eq,
    dataProcFPSIMDSeg10_eq,
    dataProcFPSIMDSeg11_eq,
    dataProcFPSIMDSeg12_eq,
    dataProcFPSIMDSeg13_eq,
    dataProcFPSIMDSeg14_eq,
    dataProcFPSIMDSeg15_eq, run_correct]
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
