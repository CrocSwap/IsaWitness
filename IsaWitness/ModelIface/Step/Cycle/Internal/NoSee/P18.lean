/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.NoSee.P17

/-! # No `Error_See` summaries, part 18 of 22 (D812 / decision 235) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser IsaWitness.ModelIface.Step.CallNoSee
namespace IsaWitness.ModelIface.Step.NoUserSum
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
public section
source_no_user2 ArmFull.Functions.AMCNTENCLR0_read : fun x0 => AMCNTENCLR0_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.AMCNTENCLR0_write : fun x0 => AMCNTENCLR0_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.AMCNTENSET1_read : fun x0 => AMCNTENSET1_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.AMCNTENSET1_write : fun x0 => AMCNTENSET1_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.AMCR_read : fun x0 => AMCR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.AMCR_write : fun x0 => AMCR_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.ERRIDR_read : fun x0 => ERRIDR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.ERRIDR_write : fun x0 => ERRIDR_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.ERRSELR_read : fun x0 => ERRSELR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.ERRSELR_write : fun x0 => ERRSELR_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.DISR_read : fun x0 => DISR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.DISR_write : fun x0 => DISR_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.VDFSR_read : fun x0 => VDFSR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.VDFSR_write : fun x0 => VDFSR_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.VDISR_read : fun x0 => VDISR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.VDISR_write : fun x0 => VDISR_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.EDSCR2_write : fun x0 => EDSCR2_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.EDECCR_write : fun x0 => EDECCR_write x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_AutoGen_ArchitectureReset__seg2 :
  fun x0 => AArch32_AutoGen_ArchitectureReset__seg2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_AutoGen_ArchitectureReset__seg3 :
  fun x0 => AArch32_AutoGen_ArchitectureReset__seg3 x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_AutoGen_ArchitectureReset :
  fun x0 => AArch32_AutoGen_ArchitectureReset x0 allowing NotSee
source_no_user2 ArmFull.Functions.ResetControlRegisters :
  fun x0 => ResetControlRegisters x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_ResetControlRegisters :
  fun x0 => AArch64_ResetControlRegisters x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_ResetGeneralRegisters :
  fun x0 => AArch64_ResetGeneralRegisters x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_ResetSIMDFPRegisters :
  fun x0 => AArch64_ResetSIMDFPRegisters x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_ResetSpecialRegisters :
  fun x0 => AArch64_ResetSpecialRegisters x0 allowing NotSee
source_no_user2 ArmFull.Functions.ResetExternalDebugRegisters :
  fun x0 => ResetExternalDebugRegisters x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TakeReset : fun x0 => AArch64_TakeReset x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_ResetControlRegisters :
  fun x0 => AArch32_ResetControlRegisters x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_ResetGeneralRegisters :
  fun x0 => AArch32_ResetGeneralRegisters x0 allowing NotSee
source_no_user2 ArmFull.Functions.Q_set : fun x0 x1 => Q_set x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_ResetSIMDFPRegisters :
  fun x0 => AArch32_ResetSIMDFPRegisters x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_ResetSpecialRegisters :
  fun x0 => AArch32_ResetSpecialRegisters x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_TakeReset : fun x0 => AArch32_TakeReset x0 allowing NotSee
source_no_user2 ArmFull.Functions.TakeReset : fun x0 => TakeReset x0 allowing NotSee
source_no_user2 ArmFull.Functions.CheckOSUnlockCatch :
  fun x0 => CheckOSUnlockCatch x0 allowing NotSee
theorem ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (restore_xt : Bool) (tempxt2 : BitVec 64) :
    NoUserBut NotSee
      (AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t restore_xt tempxt2) := by
  intro s u s' hrun
  simp only [_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt, ArmFull.sailTryCatch,
    PreSail.sailTryCatch, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, EStateM.tryCatch] at hrun
  cases h0 : _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t s with
  | ok a s1 => simp [h0] at hrun
  | error err s1 =>
    rw [h0] at hrun; dsimp only at hrun
    cases err with
    | User u0 =>
      have hu0 : NotSee u0 :=
        ArmFull.Functions.AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t s u0 s1 h0
      dsimp only at hrun
      cases restore_xt
      · simp only [Bool.false_eq_true, ite_false, pure_bind, ArmFull.sailThrow,
          PreSail.sailThrow, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun
        injection hrun with he _; injection he with hu; subst hu; exact hu0
      · simp only [ite_true, bind, EStateM.bind] at hrun
        cases hx : _root_.ArmFull.Functions.X_set t 64 tempxt2
            (EStateM.Backtrackable.restore s1 (EStateM.Backtrackable.save s)) with
        | error err2 s2 =>
          rw [hx] at hrun
          injection hrun with he _; subst he
          exact ArmFull.Functions.X_set t 64 tempxt2 _ u s2 hx
        | ok _ s2 =>
          rw [hx] at hrun
          simp only [ArmFull.sailThrow, PreSail.sailThrow, throw, throwThe,
            MonadExceptOf.throw, EStateM.throw] at hrun
          injection hrun with he _; injection he with hu; subst hu; exact hu0
    | _ => simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hrun

source_no_user2 ArmFull.Functions.AArch64_SysRegWrite :
  fun x0 x1 x2 x3 x4 x5 => AArch64_SysRegWrite x0 x1 x2 x3 x4 x5 allowing NotSee
source_no_user2 ArmFull.Functions.execute_aarch64_instrs_system_register_system :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    execute_aarch64_instrs_system_register_system x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_RVALE3IS_SysOpsWrite_7257c0dcb24e4a80 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_RVALE3IS_SysOpsWrite_7257c0dcb24e4a80 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TLBI_VA :
  fun x0 x1 x2 x3 x4 x5 x6 => AArch64_TLBI_VA x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_VALE3_SysOpsWrite_6432751b5694bad8 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_VALE3_SysOpsWrite_6432751b5694bad8 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.CreateAccDescGCS :
  fun x0 x1 => CreateAccDescGCS x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.GCSPCRSelected : fun x0 => GCSPCRSelected x0 allowing NotSee
source_no_user2 ArmFull.Functions.GCSEnabled : fun x0 => GCSEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.GetCurrentGCSPointer :
  fun x0 => GetCurrentGCSPointer x0 allowing NotSee
source_no_user2 ArmFull.Functions.SetCurrentGCSPointer :
  fun x0 => SetCurrentGCSPointer x0 allowing NotSee
source_no_user2 ArmFull.Functions.GCSDataCheckException :
  fun x0 => GCSDataCheckException x0 allowing NotSee
source_no_user2 ArmFull.Functions.GCSSS2 : fun x0 => GCSSS2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.GCSSS2_SysInstrWithResult_f9ffdfaa333b34bf :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    GCSSS2_SysInstrWithResult_f9ffdfaa333b34bf x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.GCSPOPM : fun x0 => GCSPOPM x0 allowing NotSee
source_no_user2 ArmFull.Functions.GCSPOPM_SysInstrWithResult_785f34ad5cd557fe :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    GCSPOPM_SysInstrWithResult_785f34ad5cd557fe x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_AutoGen_SysInstrWithResult :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    AArch64_AutoGen_SysInstrWithResult x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.HaveMTECanonicalTagCheckingExt :
  fun x0 => HaveMTECanonicalTagCheckingExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_GetS2TLBContext :
  fun x0 => AArch32_GetS2TLBContext x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_MAIRAttr :
  fun x0 x1 => AArch32_MAIRAttr x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TLBI_RPA :
  fun x0 x1 x2 => AArch64_TLBI_RPA x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_RPALOS_SysOpsWrite_a11d11817d32a6eb :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_RPALOS_SysOpsWrite_a11d11817d32a6eb x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_RVAALE1_SysOpsWrite_2add4c21d48f4ea4 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_RVAALE1_SysOpsWrite_2add4c21d48f4ea4 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.DC_CIGDSW_SysOpsWrite_b520ae0cd5c0ff01 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    DC_CIGDSW_SysOpsWrite_b520ae0cd5c0ff01 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.DC_IGDVAC_SysOpsWrite_2b2dc8b1efa4218a :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    DC_IGDVAC_SysOpsWrite_2b2dc8b1efa4218a x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_VAALE1_SysOpsWrite_51c1b09ad1bac112 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_VAALE1_SysOpsWrite_51c1b09ad1bac112 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.CreateAccDescDCZero :
  fun x0 x1 => CreateAccDescDCZero x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_DataMemZero :
  fun x0 x1 x2 x3 => AArch64_DataMemZero x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.PhysMemTagWrite :
  fun x0 x1 x2 => PhysMemTagWrite x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TagMemZero :
  fun x0 x1 x2 x3 => AArch64_TagMemZero x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_MemZero :
  fun x0 x1 => AArch64_MemZero x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_RVAAE1IS_SysOpsWrite_1ddd15964002c062 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_RVAAE1IS_SysOpsWrite_1ddd15964002c062 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_RPAOS_SysOpsWrite_a15697b49d6ed58f :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_RPAOS_SysOpsWrite_a15697b49d6ed58f x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.DC_CIGVAC_SysOpsWrite_8404661bd642a412 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    DC_CIGVAC_SysOpsWrite_8404661bd642a412 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.DC_IGSW_SysOpsWrite_b40e0b982eab4603 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    DC_IGSW_SysOpsWrite_b40e0b982eab4603 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TLBI_RIPAS2 :
  fun x0 x1 x2 x3 x4 x5 x6 => AArch64_TLBI_RIPAS2 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_RIPAS2LE1OS_SysOpsWrite_d4ca3cdc19ea21bb :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_RIPAS2LE1OS_SysOpsWrite_d4ca3cdc19ea21bb x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_VAE1OS_SysOpsWrite_8c67238bf7f814e9 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_VAE1OS_SysOpsWrite_8c67238bf7f814e9 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_RVALE2_SysOpsWrite_a051bc1bccde7cd9 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_RVALE2_SysOpsWrite_a051bc1bccde7cd9 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_GetS2TTWParams :
  fun x0 => AArch32_GetS2TTWParams x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S2Walk :
  fun x0 x1 x2 x3 x4 => AArch32_S2Walk x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S2HasPermissionsFault :
  fun x0 x1 x2 x3 => AArch32_S2HasPermissionsFault x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S2Translate :
  fun x0 x1 x2 x3 x4 => AArch32_S2Translate x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.CreateAccDescAT :
  fun x0 x1 x2 x3 => CreateAccDescAT x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_TLBContextEL2 :
  fun x0 => AArch32_TLBContextEL2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_EL2Enabled :
  fun x0 => AArch32_EL2Enabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_VARange : fun x0 => __UNKNOWN_VARange x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_GetVARange :
  fun x0 x1 x2 => AArch32_GetVARange x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_TLBContextEL10 :
  fun x0 x1 => AArch32_TLBContextEL10 x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_TLBContextEL30 :
  fun x0 => AArch32_TLBContextEL30 x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_GetS1TLBContext :
  fun x0 x1 x2 => AArch32_GetS1TLBContext x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_GetTranslationStartInfo :
  fun x0 x1 x2 x3 x4 => AArch32_GetTranslationStartInfo x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1Enabled :
  fun x0 x1 => AArch32_S1Enabled x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1ICacheEnabled :
  fun x0 => AArch32_S1ICacheEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1DisabledOutput :
  fun x0 x1 x2 x3 x4 => AArch32_S1DisabledOutput x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_HaveHPDExt :
  fun x0 => AArch32_HaveHPDExt x0 allowing NotSee
source_no_user2 ArmFull.Functions.HMAIR1_read : fun x0 => HMAIR1_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.HMAIR0_read : fun x0 => HMAIR0_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1TTWParamsEL2 :
  fun x0 => AArch32_S1TTWParamsEL2 x0 allowing NotSee
source_no_user2 ArmFull.Functions.MAIR1_NS_read : fun x0 => MAIR1_NS_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.MAIR0_NS_read : fun x0 => MAIR0_NS_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_MAIR1_Type :
  fun x0 x1 => undefined_MAIR1_Type x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.MAIR1_S_read : fun x0 => MAIR1_S_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.MAIR1_read : fun x0 => MAIR1_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_MAIR0_Type :
  fun x0 x1 => undefined_MAIR0_Type x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.MAIR0_S_read : fun x0 => MAIR0_S_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.MAIR0_read : fun x0 => MAIR0_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1TTWParamsEL10 :
  fun x0 => AArch32_S1TTWParamsEL10 x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1TTWParamsEL30 :
  fun x0 => AArch32_S1TTWParamsEL30 x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_GetS1TTWParams :
  fun x0 x1 => AArch32_GetS1TTWParams x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_VAIsOutOfRange :
  fun x0 x1 x2 => AArch32_VAIsOutOfRange x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1DCacheEnabled :
  fun x0 => AArch32_S1DCacheEnabled x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1WalkLD :
  fun x0 x1 x2 x3 x4 => AArch32_S1WalkLD x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1LDHasPermissionsFault :
  fun x0 x1 x2 x3 x4 x5 => AArch32_S1LDHasPermissionsFault x0 x1 x2 x3 x4 x5 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1TranslateLD :
  fun x0 x1 x2 x3 x4 => AArch32_S1TranslateLD x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_SDFType : fun x0 => __UNKNOWN_SDFType x0 allowing NotSee
source_no_user2 ArmFull.Functions.__UNKNOWN_MemoryAttributes :
  fun x0 => __UNKNOWN_MemoryAttributes x0 allowing NotSee
source_no_user2 ArmFull.Functions.__IMPDEF_MemoryAttributes :
  fun x0 => __IMPDEF_MemoryAttributes x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_RemappedTEXDecode :
  fun x0 x1 x2 x3 x4 => AArch32_RemappedTEXDecode x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.RemapRegsHaveResetValues :
  fun x0 => RemapRegsHaveResetValues x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_DefaultTEXDecode :
  fun x0 x1 x2 x3 => AArch32_DefaultTEXDecode x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1WalkSD :
  fun x0 x1 x2 x3 => AArch32_S1WalkSD x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.DACR_NS_read : fun x0 => DACR_NS_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_DACR_Type :
  fun x0 x1 => undefined_DACR_Type x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.DACR_read : fun x0 => DACR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_OutputDomain :
  fun x0 x1 => AArch32_OutputDomain x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1SDHasPermissionsFault :
  fun x0 x1 x2 x3 x4 => AArch32_S1SDHasPermissionsFault x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_SDStageOA :
  fun x0 x1 x2 => AArch32_SDStageOA x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch32_S1TranslateSD :
  fun x0 x1 x2 x3 x4 => AArch32_S1TranslateSD x0 x1 x2 x3 x4 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_isPARFormatD128 :
  fun x0 x1 => AArch64_isPARFormatD128 x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.ReportedPARShareability :
  fun x0 => ReportedPARShareability x0 allowing NotSee
source_no_user2 ArmFull.Functions.EncodePARAttrs : fun x0 => EncodePARAttrs x0 allowing NotSee
source_no_user2 ArmFull.Functions.ReportedPARAttrs : fun x0 => ReportedPARAttrs x0 allowing NotSee
source_no_user2 ArmFull.Functions.__IMPDEF_bit : fun x0 => __IMPDEF_bit x0 allowing NotSee
source_no_user2 ArmFull.Functions.SecurityStateForRegime :
  fun x0 => SecurityStateForRegime x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_PARFaultStatus :
  fun x0 => AArch64_PARFaultStatus x0 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_EncodePAR :
  fun x0 x1 x2 => AArch64_EncodePAR x0 x1 x2 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_AT :
  fun x0 x1 x2 x3 => AArch64_AT x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.AT_S1E3R_SysOpsWrite_260837ba334806bd :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    AT_S1E3R_SysOpsWrite_260837ba334806bd x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_RVAE2IS_SysOpsWrite_16afb405c0e2ea02 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_RVAE2IS_SysOpsWrite_16afb405c0e2ea02 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.ELR_read : fun x0 => ELR_read x0 allowing NotSee
source_no_user2 ArmFull.Functions.ELR_read__1 : fun x0 => ELR_read__1 x0 allowing NotSee
source_no_user2 ArmFull.Functions.CheckGCSExRecord :
  fun x0 x1 x2 x3 => CheckGCSExRecord x0 x1 x2 x3 allowing NotSee
source_no_user2 ArmFull.Functions.GCSPOPCX : fun x0 => GCSPOPCX x0 allowing NotSee
source_no_user2 ArmFull.Functions.GCSPOPCX_SysOpsWrite_8b33b35a7177cc05 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    GCSPOPCX_SysOpsWrite_8b33b35a7177cc05 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.AArch64_TLBI_IPAS2 :
  fun x0 x1 x2 x3 x4 x5 x6 => AArch64_TLBI_IPAS2 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_IPAS2E1_SysOpsWrite_b3136916ac77cb10 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_IPAS2E1_SysOpsWrite_b3136916ac77cb10 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_IPAS2E1OS_SysOpsWrite_309d90a600b530a7 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_IPAS2E1OS_SysOpsWrite_309d90a600b530a7 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_RVAE3IS_SysOpsWrite_e7bda4e5b52e0dd2 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_RVAE3IS_SysOpsWrite_e7bda4e5b52e0dd2 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.DC_CVAP_SysOpsWrite_6979d303ac43aa55 :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    DC_CVAP_SysOpsWrite_6979d303ac43aa55 x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.TLBI_VAAE1IS_SysOpsWrite_b0e95e7b2139780d :
  fun x0 x1 x2 x3 x4 x5 x6 =>
    TLBI_VAAE1IS_SysOpsWrite_b0e95e7b2139780d x0 x1 x2 x3 x4 x5 x6 allowing NotSee
source_no_user2 ArmFull.Functions.AddGCSRecord : fun x0 => AddGCSRecord x0 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_RestrictType :
  fun x0 x1 => undefined_RestrictType x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.undefined_ExecutionCntxt :
  fun x0 x1 => undefined_ExecutionCntxt x0 x1 allowing NotSee
source_no_user2 ArmFull.Functions.TargetSecurityState :
  fun x0 x1 => TargetSecurityState x0 x1 allowing NotSee
end
end IsaWitness.ModelIface.Step.NoUserSum
