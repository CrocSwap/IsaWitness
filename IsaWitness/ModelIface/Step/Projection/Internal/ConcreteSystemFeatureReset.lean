/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.SystemFeatureReset
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.RegisterAgreement
    IsaWitness.Std.UserView.ConcreteSystemWrite
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
public section

private structure FlagRow where
  feature : Feature
  enabled : RegisterRef Regs Bool
  agreed : InScope (readReg enabled : SailM Bool)

private theorem fRead : InScope (readReg Register.FeatureImpl : SailM (Vector Bool 259)) := by
  apply fromRequires
  raw_register_with pstate_subset pstateIn resolving system_write_member

private theorem fWrite (flags : Vector Bool 259) :
    InScope (writeReg Register.FeatureImpl flags : SailM Unit) := by
  apply fromRequires
  raw_register_with pstate_subset pstateIn resolving system_write_member

private def initRows (rows : List FlagRow) (tail : SailM Unit) : SailM Unit :=
  match rows with
  | [] => tail
  | row :: next => do
    let old ← readReg Register.FeatureImpl
    let en ← readReg row.enabled
    writeReg Register.FeatureImpl
        (vectorUpdate old (Sail.Int.toNatChecked (num_of_Feature row.feature)) en)
    initRows next tail

private theorem initRows_agreement (rows : List FlagRow) (tail : SailM Unit) (ht : InScope tail) :
    InScope (initRows rows tail) := by
  induction rows with
  | nil => exact ht
  | cons row rows ir =>
    unfold initRows
    exact (closed IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct).bind _ _ fRead
        (fun old =>
      (closed IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct).bind _ _ row.agreed
          (fun en =>
        (closed IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct).bind _ _ (fWrite _)
          (fun _ => ir)))

theorem
    _root_.IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.C27cEnsureDebugConfig
    :
    prop_stmt% @_root_.ArmFull.Functions.C27cEnsureDebugConfig (@InScope) := by
  intros
  unfold _root_.ArmFull.Functions.C27cEnsureDebugConfig
  systemWriteStep


private def flags0 : List FlagRow := [
  ⟨.FEAT_AA32EL0, Register.FEAT_AA32EL0_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AA32EL1, Register.FEAT_AA32EL1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AA32EL2, Register.FEAT_AA32EL2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AA32EL3, Register.FEAT_AA32EL3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AA64EL0, Register.FEAT_AA64EL0_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AA64EL1, Register.FEAT_AA64EL1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AA64EL2, Register.FEAT_AA64EL2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AA64EL3, Register.FEAT_AA64EL3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_EL0, Register.FEAT_EL0_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_EL1, Register.FEAT_EL1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_EL2, Register.FEAT_EL2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_EL3, Register.FEAT_EL3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AES, Register.FEAT_AES_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AdvSIMD, Register.FEAT_AdvSIMD_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CSV2_1p1, Register.FEAT_CSV2_1p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CSV2_1p2, Register.FEAT_CSV2_1p2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CSV2_2, Register.FEAT_CSV2_2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CSV2_3, Register.FEAT_CSV2_3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_DoubleLock, Register.FEAT_DoubleLock_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ETMv4, Register.FEAT_ETMv4_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags1 : List FlagRow := [
  ⟨.FEAT_ETMv4p1, Register.FEAT_ETMv4p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ETMv4p2, Register.FEAT_ETMv4p2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ETMv4p3, Register.FEAT_ETMv4p3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ETMv4p4, Register.FEAT_ETMv4p4_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ETMv4p5, Register.FEAT_ETMv4p5_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ETMv4p6, Register.FEAT_ETMv4p6_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ETS2, Register.FEAT_ETS2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FP, Register.FEAT_FP_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_GICv3, Register.FEAT_GICv3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_GICv3_LEGACY, Register.FEAT_GICv3_LEGACY_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_GICv3_TDIR, Register.FEAT_GICv3_TDIR_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_GICv3p1, Register.FEAT_GICv3p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_GICv4, Register.FEAT_GICv4_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_GICv4p1, Register.FEAT_GICv4p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_IVIPT, Register.FEAT_IVIPT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PCSRv8, Register.FEAT_PCSRv8_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMULL, Register.FEAT_PMULL_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3, Register.FEAT_PMUv3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3_EXT, Register.FEAT_PMUv3_EXT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3_EXT32, Register.FEAT_PMUv3_EXT32_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags2 : List FlagRow := [
  ⟨.FEAT_SHA1, Register.FEAT_SHA1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SHA256, Register.FEAT_SHA256_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TRC_EXT, Register.FEAT_TRC_EXT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TRC_SR, Register.FEAT_TRC_SR_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_nTLBPA, Register.FEAT_nTLBPA_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CRC32, Register.FEAT_CRC32_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_Debugv8p1, Register.FEAT_Debugv8p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_HAFDBS, Register.FEAT_HAFDBS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_HPDS, Register.FEAT_HPDS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LOR, Register.FEAT_LOR_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LSE, Register.FEAT_LSE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PAN, Register.FEAT_PAN_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3p1, Register.FEAT_PMUv3p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RDM, Register.FEAT_RDM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_VHE, Register.FEAT_VHE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_VMID16, Register.FEAT_VMID16_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AA32BF16, Register.FEAT_AA32BF16_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AA32HPD, Register.FEAT_AA32HPD_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AA32I8MM, Register.FEAT_AA32I8MM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ASMv8p2, Register.FEAT_ASMv8p2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags3 : List FlagRow := [
  ⟨.FEAT_DPB, Register.FEAT_DPB_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_Debugv8p2, Register.FEAT_Debugv8p2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_EDHSR, Register.FEAT_EDHSR_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_F32MM, Register.FEAT_F32MM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_F64MM, Register.FEAT_F64MM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FP16, Register.FEAT_FP16_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_HPDS2, Register.FEAT_HPDS2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_I8MM, Register.FEAT_I8MM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_IESB, Register.FEAT_IESB_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LPA, Register.FEAT_LPA_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LSMAOC, Register.FEAT_LSMAOC_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LVA, Register.FEAT_LVA_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MPAM, Register.FEAT_MPAM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PAN2, Register.FEAT_PAN2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PCSRv8p2, Register.FEAT_PCSRv8p2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RAS, Register.FEAT_RAS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SHA3, Register.FEAT_SHA3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SHA512, Register.FEAT_SHA512_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SM3, Register.FEAT_SM3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SM4, Register.FEAT_SM4_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags4 : List FlagRow := [
  ⟨.FEAT_SPE, Register.FEAT_SPE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SVE, Register.FEAT_SVE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TTCNP, Register.FEAT_TTCNP_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_UAO, Register.FEAT_UAO_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_VPIPT, Register.FEAT_VPIPT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_XNX, Register.FEAT_XNX_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CCIDX, Register.FEAT_CCIDX_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CONSTPACFIELD, Register.FEAT_CONSTPACFIELD_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_EPAC, Register.FEAT_EPAC_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FCMA, Register.FEAT_FCMA_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FPAC, Register.FEAT_FPAC_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FPACCOMBINE, Register.FEAT_FPACCOMBINE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_JSCVT, Register.FEAT_JSCVT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LRCPC, Register.FEAT_LRCPC_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_NV, Register.FEAT_NV_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PACIMP, Register.FEAT_PACIMP_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PACQARMA3, Register.FEAT_PACQARMA3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PACQARMA5, Register.FEAT_PACQARMA5_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PAuth, Register.FEAT_PAuth_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SPEv1p1, Register.FEAT_SPEv1p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags5 : List FlagRow := [
  ⟨.FEAT_AMUv1, Register.FEAT_AMUv1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_BBM, Register.FEAT_BBM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CNTSC, Register.FEAT_CNTSC_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_DIT, Register.FEAT_DIT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_Debugv8p4, Register.FEAT_Debugv8p4_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_DotProd, Register.FEAT_DotProd_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_DoubleFault, Register.FEAT_DoubleFault_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FHM, Register.FEAT_FHM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FlagM, Register.FEAT_FlagM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_IDST, Register.FEAT_IDST_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LRCPC2, Register.FEAT_LRCPC2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LSE2, Register.FEAT_LSE2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_NV2, Register.FEAT_NV2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3p4, Register.FEAT_PMUv3p4_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RASSAv1p1, Register.FEAT_RASSAv1p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RASv1p1, Register.FEAT_RASv1p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_S2FWB, Register.FEAT_S2FWB_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SEL2, Register.FEAT_SEL2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TLBIOS, Register.FEAT_TLBIOS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TLBIRANGE, Register.FEAT_TLBIRANGE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags6 : List FlagRow := [
  ⟨.FEAT_TRF, Register.FEAT_TRF_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TTL, Register.FEAT_TTL_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TTST, Register.FEAT_TTST_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_BTI, Register.FEAT_BTI_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CSV2, Register.FEAT_CSV2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CSV3, Register.FEAT_CSV3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_DPB2, Register.FEAT_DPB2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_E0PD, Register.FEAT_E0PD_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_EVT, Register.FEAT_EVT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ExS, Register.FEAT_ExS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FRINTTS, Register.FEAT_FRINTTS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FlagM2, Register.FEAT_FlagM2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_GTG, Register.FEAT_GTG_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTE, Register.FEAT_MTE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTE2, Register.FEAT_MTE2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3p5, Register.FEAT_PMUv3p5_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RNG, Register.FEAT_RNG_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RNG_TRAP, Register.FEAT_RNG_TRAP_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SB, Register.FEAT_SB_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SPECRES, Register.FEAT_SPECRES_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags7 : List FlagRow := [
  ⟨.FEAT_SSBS, Register.FEAT_SSBS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SSBS2, Register.FEAT_SSBS2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AMUv1p1, Register.FEAT_AMUv1p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_BF16, Register.FEAT_BF16_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_DGH, Register.FEAT_DGH_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ECV, Register.FEAT_ECV_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FGT, Register.FEAT_FGT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_HPMN0, Register.FEAT_HPMN0_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MPAMv0p1, Register.FEAT_MPAMv0p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MPAMv1p1, Register.FEAT_MPAMv1p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTPMU, Register.FEAT_MTPMU_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PAuth2, Register.FEAT_PAuth2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TWED, Register.FEAT_TWED_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AFP, Register.FEAT_AFP_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_EBF16, Register.FEAT_EBF16_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_HCX, Register.FEAT_HCX_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LPA2, Register.FEAT_LPA2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LS64, Register.FEAT_LS64_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LS64_ACCDATA, Register.FEAT_LS64_ACCDATA_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LS64_V, Register.FEAT_LS64_V_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags8 : List FlagRow := [
  ⟨.FEAT_MTE3, Register.FEAT_MTE3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PAN3, Register.FEAT_PAN3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3p7, Register.FEAT_PMUv3p7_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RPRES, Register.FEAT_RPRES_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SPEv1p2, Register.FEAT_SPEv1p2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_WFxT, Register.FEAT_WFxT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_XS, Register.FEAT_XS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CMOW, Register.FEAT_CMOW_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_Debugv8p8, Register.FEAT_Debugv8p8_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_GICv3_NMI, Register.FEAT_GICv3_NMI_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_HBC, Register.FEAT_HBC_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MOPS, Register.FEAT_MOPS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_NMI, Register.FEAT_NMI_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3_EXT64, Register.FEAT_PMUv3_EXT64_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3_TH, Register.FEAT_PMUv3_TH_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3p8, Register.FEAT_PMUv3p8_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SCTLR2, Register.FEAT_SCTLR2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SPEv1p3, Register.FEAT_SPEv1p3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TCR2, Register.FEAT_TCR2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TIDCP1, Register.FEAT_TIDCP1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags9 : List FlagRow := [
  ⟨.FEAT_ADERR, Register.FEAT_ADERR_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_AIE, Register.FEAT_AIE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ANERR, Register.FEAT_ANERR_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CLRBHB, Register.FEAT_CLRBHB_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CSSC, Register.FEAT_CSSC_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_Debugv8p9, Register.FEAT_Debugv8p9_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_DoubleFault2, Register.FEAT_DoubleFault2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ECBHB, Register.FEAT_ECBHB_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_FGT2, Register.FEAT_FGT2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_HAFT, Register.FEAT_HAFT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LRCPC3, Register.FEAT_LRCPC3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTE4, Register.FEAT_MTE4_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTE_ASYM_FAULT, Register.FEAT_MTE_ASYM_FAULT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTE_ASYNC, Register.FEAT_MTE_ASYNC_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTE_CANONICAL_TAGS, Register.FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTE_NO_ADDRESS_TAGS, Register.FEAT_MTE_NO_ADDRESS_TAGS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTE_PERM, Register.FEAT_MTE_PERM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTE_STORE_ONLY, Register.FEAT_MTE_STORE_ONLY_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MTE_TAGGED_FAR, Register.FEAT_MTE_TAGGED_FAR_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PCSRv8p9, Register.FEAT_PCSRv8p9_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags10 : List FlagRow := [
  ⟨.FEAT_PFAR, Register.FEAT_PFAR_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3_EDGE, Register.FEAT_PMUv3_EDGE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3_ICNTR, Register.FEAT_PMUv3_ICNTR_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3_SS, Register.FEAT_PMUv3_SS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PMUv3p9, Register.FEAT_PMUv3p9_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_PRFMSLC, Register.FEAT_PRFMSLC_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RASSAv2, Register.FEAT_RASSAv2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RASv2, Register.FEAT_RASv2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RPRFM, Register.FEAT_RPRFM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_S1PIE, Register.FEAT_S1PIE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_S1POE, Register.FEAT_S1POE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_S2PIE, Register.FEAT_S2PIE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_S2POE, Register.FEAT_S2POE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SPECRES2, Register.FEAT_SPECRES2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SPE_CRR, Register.FEAT_SPE_CRR_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SPE_FDS, Register.FEAT_SPE_FDS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SPEv1p4, Register.FEAT_SPEv1p4_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SPMU, Register.FEAT_SPMU_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_THE, Register.FEAT_THE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_DoPD, Register.FEAT_DoPD_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags11 : List FlagRow := [
  ⟨.FEAT_ETE, Register.FEAT_ETE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SVE2, Register.FEAT_SVE2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SVE_AES, Register.FEAT_SVE_AES_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SVE_BitPerm, Register.FEAT_SVE_BitPerm_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SVE_PMULL128, Register.FEAT_SVE_PMULL128_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SVE_SHA3, Register.FEAT_SVE_SHA3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SVE_SM4, Register.FEAT_SVE_SM4_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TME, Register.FEAT_TME_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TRBE, Register.FEAT_TRBE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ETEv1p1, Register.FEAT_ETEv1p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_BRBE, Register.FEAT_BRBE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ETEv1p2, Register.FEAT_ETEv1p2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_RME, Register.FEAT_RME_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SME, Register.FEAT_SME_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SME_F64F64, Register.FEAT_SME_F64F64_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SME_FA64, Register.FEAT_SME_FA64_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SME_I16I64, Register.FEAT_SME_I16I64_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_BRBEv1p1, Register.FEAT_BRBEv1p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_MEC, Register.FEAT_MEC_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SME2, Register.FEAT_SME2_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags12 : List FlagRow := [
  ⟨.FEAT_ABLE, Register.FEAT_ABLE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_CHK, Register.FEAT_CHK_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_D128, Register.FEAT_D128_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_EBEP, Register.FEAT_EBEP_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ETEv1p3, Register.FEAT_ETEv1p3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_GCS, Register.FEAT_GCS_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_ITE, Register.FEAT_ITE_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LSE128, Register.FEAT_LSE128_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_LVA3, Register.FEAT_LVA3_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SEBEP, Register.FEAT_SEBEP_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SME2p1, Register.FEAT_SME2p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SME_F16F16, Register.FEAT_SME_F16F16_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SVE2p1, Register.FEAT_SVE2p1_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SVE_B16B16, Register.FEAT_SVE_B16B16_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SYSINSTR128, Register.FEAT_SYSINSTR128_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_SYSREG128, Register.FEAT_SYSREG128_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TRBE_EXT, Register.FEAT_TRBE_EXT_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩,
  ⟨.FEAT_TRBE_MPAM, Register.FEAT_TRBE_MPAM_IMPLEMENTED, by
      apply fromRequires; raw_register_with pstate_subset pstateIn resolving system_write_member⟩]

private def flags : List FlagRow := flags0 ++ flags1 ++ flags2 ++ flags3 ++ flags4 ++ flags5 ++
    flags6 ++ flags7 ++ flags8 ++ flags9 ++ flags10 ++ flags11 ++ flags12

private theorem featureInitSource (u : Unit) :
    InitFeatureImpl u = initRows flags (C27cEnsureDebugConfig ()) := by
  cases u
  rfl

theorem _root_.IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.InitFeatureImpl
    (u : Unit) : InScope (InitFeatureImpl u) := by
  rw [featureInitSource]
  exact initRows_agreement _ _ (Leaf.ArmFull.Functions.C27cEnsureDebugConfig ())


end
end IsaWitness.Std.UserView.SystemFeatureReset
