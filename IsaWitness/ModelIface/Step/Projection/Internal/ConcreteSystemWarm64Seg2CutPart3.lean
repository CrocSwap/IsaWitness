/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard01
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Register ArmFull.Functions
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
namespace IsaWitness.Std.UserView.ConcreteSystemWrite.Seg2Parts
public section

@[expose] def seg2_p3 (cold : Bool) : SailM Bool := do
  let w__1004 ← (( do readReg ID_AA64ISAR2_EL1 ) : SailM (BitVec 64) )
  writeReg ID_AA64ISAR2_EL1 (Sail.BitVec.updateSubrange w__1004 47 44 0b0000#4)
  let w__1005 ← (( do readReg CPTR_EL3 ) : SailM (BitVec 64) )
  writeReg CPTR_EL3 (Sail.BitVec.updateSubrange w__1005 63 32 0b00000000000000000000000000000000#32)
  let w__1006 ← (( do readReg CPTR_EL3 ) : SailM (BitVec 64) )
  writeReg CPTR_EL3 (Sail.BitVec.updateSubrange w__1006 29 21 0b000000000#9)
  let w__1007 ← (( do readReg CPTR_EL3 ) : SailM (BitVec 64) )
  writeReg CPTR_EL3 (Sail.BitVec.updateSubrange w__1007 19 13 0b0000000#7)
  let w__1008 ← (( do readReg CPTR_EL3 ) : SailM (BitVec 64) )
  writeReg CPTR_EL3 (BitVec.update w__1008 11 (Bit 0#1))
  let w__1009 ← (( do readReg CPTR_EL3 ) : SailM (BitVec 64) )
  writeReg CPTR_EL3 (BitVec.update w__1009 9 (Bit 0#1))
  let w__1010 ← (( do readReg CPTR_EL3 ) : SailM (BitVec 64) )
  writeReg CPTR_EL3 (Sail.BitVec.updateSubrange w__1010 7 0 0b00000000#8)
  let w__1011 ← (( do readReg HFGRTR2_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1011 63 3
    0b0000000000000000000000000000000000000000000000000000000000000#61)
  let w__1013 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1012 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1012) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1013 : Bool)
  then
    (do
      let w__1014 ← (( do readReg HFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1014 2 2 0#1))
  else
    (do
      let w__1015 ← (( do readReg HFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1016 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1015 2 2 w__1016))
  let w__1018 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1017 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1017) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1018 : Bool)
  then
    (do
      let w__1019 ← (( do readReg HFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1019 1 1 0#1))
  else
    (do
      let w__1020 ← (( do readReg HFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1021 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1020 1 1 w__1021))
  let w__1023 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1022 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1022) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1023 : Bool)
  then
    (do
      let w__1024 ← (( do readReg HFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1024 0 0 0#1))
  else
    (do
      let w__1025 ← (( do readReg HFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1026 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1025 0 0 w__1026))
  let w__1027 ← (( do readReg ID_ISAR5_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR5_EL1 (Sail.BitVec.updateSubrange w__1027 63 32
    0b00000000000000000000000000000000#32)
  let w__1028 ← (( do readReg ID_ISAR5_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR5_EL1 (Sail.BitVec.updateSubrange w__1028 23 20 0b0000#4)
  let w__1029 ← (( do readReg ID_ISAR5_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR5_EL1 (Sail.BitVec.updateSubrange w__1029 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__1030 ← (( do readReg RMR_EL3 ) : SailM (BitVec 64) )
  writeReg RMR_EL3 (Sail.BitVec.updateSubrange w__1030 63 2
    0b00000000000000000000000000000000000000000000000000000000000000#62)
  let w__1031 ← (( do readReg RMR_EL3 ) : SailM (BitVec 64) )
  writeReg RMR_EL3 (Sail.BitVec.updateSubrange w__1031 1 1 0#1)
  let w__1032 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1032 63 32
    0b00000000000000000000000000000000#32)
  let w__1033 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1033 31 27 0b00000#5)
  let w__1034 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1034 26 16 0b00000000000#11)
  let w__1035 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1035 15 15 0#1)
  let w__1036 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1036 14 14 0#1)
  let w__1037 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1037 13 13 0#1)
  let w__1038 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1038 12 12 0#1)
  let w__1039 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1039 11 11 0#1)
  let w__1040 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1040 10 10 0#1)
  let w__1041 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (BitVec.update w__1041 9 (Bit 0#1))
  let w__1042 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1042 8 8 0#1)
  let w__1043 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1043 7 7 0#1)
  let w__1044 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1044 6 6 0#1)
  let w__1045 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1045 5 5 0#1)
  let w__1046 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1046 4 4 0#1)
  let w__1047 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1047 3 3 0#1)
  let w__1048 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1048 2 2 0#1)
  let w__1049 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1049 1 1 0#1)
  let w__1050 ← (( do readReg ICH_HCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_HCR_EL2 (Sail.BitVec.updateSubrange w__1050 0 0 0#1)
  let w__1051 ← (( do readReg ICC_IGRPEN0_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_IGRPEN0_EL1 (Sail.BitVec.updateSubrange w__1051 63 1
    0b000000000000000000000000000000000000000000000000000000000000000#63)
  let w__1052 ← (( do readReg ICC_IGRPEN0_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_IGRPEN0_EL1 (Sail.BitVec.updateSubrange w__1052 0 0 0#1)
  let w__1053 ← (( do readReg CNTHPS_TVAL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHPS_TVAL_EL2 (Sail.BitVec.updateSubrange w__1053 63 32
    0b00000000000000000000000000000000#32)
  let w__1054 ← (( do (ICC_BPR1_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_BPR1_EL1_write
    (Mk_ICC_BPR1_EL1_Type
      (set_slice 61 w__1054 3 0b0000000000000000000000000000000000000000000000000000000000000#61)))
  let w__1055 ← (( do readReg MECID_A1_EL2 ) : SailM (BitVec 64) )
  writeReg MECID_A1_EL2 (Sail.BitVec.updateSubrange w__1055 63 16
    0b000000000000000000000000000000000000000000000000#48)
  let w__1056 ← (( do readReg ICC_EOIR1_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_EOIR1_EL1 (Sail.BitVec.updateSubrange w__1056 63 24
    0b0000000000000000000000000000000000000000#40)
  let w__1057 ← (( do readReg ID_AA64MMFR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_AA64MMFR0_EL1 (Sail.BitVec.updateSubrange w__1057 55 48 0b00000000#8)
  let w__1058 ← (( do readReg PMCR_EL0 ) : SailM (BitVec 64) )
  writeReg PMCR_EL0 (Sail.BitVec.updateSubrange w__1058 63 33 0b0000000000000000000000000000000#31)
  let w__1060 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        (HaveAArch32 ()))
    else (pure false) ) : SailM Bool )
  if (w__1060 : Bool)
  then
    (do
      let w__1061 ← (( do readReg PMCR_EL0 ) : SailM (BitVec 64) )
      writeReg PMCR_EL0 (Sail.BitVec.updateSubrange w__1061 32 32 0#1))
  else
    (do
      let w__1062 ← (( do readReg PMCR_EL0 ) : SailM (BitVec 64) )
      let w__1063 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg PMCR_EL0 (Sail.BitVec.updateSubrange w__1062 32 32 w__1063))
  let w__1064 ← (( do readReg PMCR_EL0 ) : SailM (BitVec 64) )
  writeReg PMCR_EL0 (BitVec.update w__1064 10 (Bit 0#1))
  let w__1065 ← (( do readReg PMCR_EL0 ) : SailM (BitVec 64) )
  writeReg PMCR_EL0 (BitVec.update w__1065 8 (Bit 0#1))
  let w__1066 ← (( do readReg PMCR_EL0 ) : SailM (BitVec 64) )
  writeReg PMCR_EL0 (Sail.BitVec.updateSubrange w__1066 0 0 0#1)
  let w__1067 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
  writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1067 63 20
    0b00000000000000000000000000000000000000000000#44)
  let w__1069 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1068 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1068) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1069 : Bool)
  then
    (do
      let w__1070 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1070 19 19 0#1))
  else
    (do
      let w__1071 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1072 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1071 19 19 w__1072))
  let w__1074 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1073 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1073) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1074 : Bool)
  then
    (do
      let w__1075 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1075 18 18 0#1))
  else
    (do
      let w__1076 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1077 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1076 18 18 w__1077))
  let w__1079 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1078 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1078) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1079 : Bool)
  then
    (do
      let w__1080 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1080 17 17 0#1))
  else
    (do
      let w__1081 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1082 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1081 17 17 w__1082))
  let w__1084 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1083 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1083) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1084 : Bool)
  then
    (do
      let w__1085 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1085 16 16 0#1))
  else
    (do
      let w__1086 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1087 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1086 16 16 w__1087))
  let w__1089 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1088 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1088) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1089 : Bool)
  then
    (do
      let w__1090 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1090 15 15 0#1))
  else
    (do
      let w__1091 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1092 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1091 15 15 w__1092))
  (pure true)

theorem seg2_part3 (cold : Bool) :
    InScope (seg2_p3 cold) := by
  unfold seg2_p3
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg2Parts
