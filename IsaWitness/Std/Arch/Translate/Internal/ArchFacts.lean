/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Translate.Internal.View
public import IsaWitness.Std.Arch.Translate.Internal.Props
public import IsaWitness.Std.Arch.Memory.Defs.StoreStmt
public import IsaWitness.Std.Arch.Exception.Internal.Stmts
public import IsaWitness.Std.Base.Schema

@[expose] public section

/-!
# L1 architecture facts C1–C3 (Phase 0: statements)

Three generic facts about the Arm model, for the L1 cycle theorem to consume. Pure architecture: nothing here
names a program, an OS, a chip profile or a recorded run.

* **C1** (`IdRegMrsTrap`): an EL0 `MRS` of any encoding in the feature-ID space (op0 = 3, op1 = 0, CRn = 0,
  CRm = 0..7, every op2) takes a System-register trap (EC 0x18) with the architected ISS, to EL2 when EL2 is
  enabled and `HCR_EL2.TGE = 1`, otherwise to EL1, whenever FEAT_IDST is implemented and EL2 has no AArch32
  (FEAT_AA32EL2 not implemented). C1 amended by Doug 2026-12-09 (the FEAT_AA32EL2 hypothesis).
* **C2** (`TranslationStable`): two states that agree on the translation-control registers and on every
  descriptor byte the EL0 walk of `va` reads give the same configuration, the same translation and the same EL0
  views of `va`. C2 register list amended by Doug 2026-12-09 (TTBR alias storage, implementation parameters,
  `*_IMPLEMENTED` switches, EL3 / AArch32 controls). C2 list: PSTATE.EL/nRW and HTTBR added by Doug 2026-12-09.
* **C3** (`WalkUpdateIsFlags`, `WalkUpdatePreservesEl0Read`): a hardware access-flag / dirty-state update writes
  only the AF and AP[2] bits of the leaf descriptor the walk read, at that descriptor's 8 bytes; so an EL0 data
  read whose physical address is outside those bytes reads the same byte at the same address afterwards.
* Every statement has a satisfiability witness of its full hypothesis set (`*_sat`, `*_satFull`; Doug's rule,
  2026-12-09).

Scope (inherited from `Translate.Spec` / `cfgAt`, never widened silently). `cfgAt` is `none` (so C2 and C3 say
nothing) with stage 2 enabled (EL1&0 regime with EL2 enabled) and with the model's TLB enabled
(`__tlb_enabled`). Inside that scope no TLB state exists to invalidate, so "no TLB invalidation" is not a
separate hypothesis. Stage 2 and a TLB-backed translation need a stage-2 / TLB specification that does not exist
yet: an explicit gap, recorded in the notes.

Scope is stage 1 only (signed off): stage-2 translation and a TLB-backed model are not covered by these facts.

THIS FILE IS A STATEMENT FILE. Every fact is a `def … : Prop`; the proofs are in `Translate.ArchFactsProof`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.ArchFacts
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Exception

set_option autoImplicit false

/-! ## C1: EL0 `MRS` of a feature-ID register -/

/-- The instruction word of `MRS Xt, S3_0_C0_C<crm>_<op2>` (op0 = 3, op1 = 0, CRn = 0; CRm = 0..7 is the
feature-ID space, so `crm` has 3 bits). Fields: [31:22] = 1101010100, L[21] = 1, op0[20:19] = 11, op1[18:16] = 0,
CRn[15:12] = 0, CRm[11:8], op2[7:5], Rt[4:0]. -/
def mrsIdWord (crm op2 : BitVec 3) (rt : BitVec 5) : BitVec 32 :=
  0xD5380000#32 ||| (crm.zeroExtend 32 <<< 8) ||| (op2.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- The ISS of a trapped AArch64 `MRS`/`MSR` (EC 0x18) for op0 = 3, op1 = 0, CRn = 0: Op0[21:20] = 11,
Op2[19:17], Op1[16:14] = 0, CRn[13:10] = 0, Rt[9:5], CRm[4:1], Direction[0] = 1 (read). -/
def idTrapIss (crm op2 : BitVec 3) (rt : BitVec 5) : BitVec 25 :=
  (3#25 <<< 20) ||| (op2.zeroExtend 25 <<< 17) ||| (rt.zeroExtend 25 <<< 5) ||| (crm.zeroExtend 25 <<< 1) ||| 1#25

/-- The Exception level an EL0 System-register trap targets: EL2 when EL2 is enabled and `HCR_EL2.TGE = 1`,
otherwise EL1. -/
def el0TrapTarget (el2Enabled : Bool) (hcr : BitVec 64) : BitVec 2 :=
  if el2Enabled && _get_HCR_EL2_Type_TGE hcr == 1#1 then 2#2 else 1#2

/-- **C1.** For every feature-ID encoding (all 64: CRm = 0..7, op2 = 0..7) and every Rt: at EL0 in AArch64 with
FEAT_IDST implemented, the model's `MRS` read `AArch64_SysRegRead 3 0 0 CRm op2 Rt` takes the exception
`AArch64_TakeException` would take for a System-register trap record (`Exception_SystemRegisterTrap`, EC 0x18 by
`ecLower`) whose ISS is `idTrapIss`, to `el0TrapTarget`, with preferred return address the `MRS` itself and
vector offset 0. Registers and memory are unchanged before entry (only the oracle's draw counters move).

Hypotheses: EL0 (`PSTATE.EL = 0`), AArch64 (`nRW = 0`), FEAT_IDST, the target level is implemented
(`HaveEL`, asserted by `AArch64_SystemAccessTrap`), and the current instruction is that `MRS` (the ISS is built
from `ThisInstr`). No trap-control register is assumed: the target is computed. -/
def IdRegMrsTrap : Prop :=
  ∀ (s : State) (crm op2 : BitVec 3) (rt : BitVec 5) (e2 : Bool),
    s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 →
    featureAt s.regs .FEAT_IDST = true → featureAt s.regs .FEAT_AA32EL2 = false →
    runVal (EL2Enabled ()) s = some e2 →
    runVal (HaveEL (el0TrapTarget e2 (Register.HCR_EL2.get s.regs))) s = some true →
    Register.__ThisInstr.get s.regs = mrsIdWord crm op2 rt →
    ∃ (rec : ExceptionRecord) (s' : State),
      rec.exceptype = .Exception_SystemRegisterTrap ∧ rec.syndrome = idTrapIss crm op2 rt ∧
      s'.regs = s.regs ∧ s'.mem = s.mem ∧
      AArch64_SysRegRead 3 0 0 crm.toNat op2.toNat rt.toNat s =
        AArch64_TakeException (el0TrapTarget e2 (Register.HCR_EL2.get s.regs)) rec s.regs._PC 0 s'

/-- C1 negative control (statement): without FEAT_IDST the same read does not trap; it is UNDEFINED. A state
with every other C1 hypothesis and FEAT_IDST off, where the model throws `Error_Undefined`. -/
def IdRegMrsTrap_needsIdst : Prop :=
  ∃ (s : State) (crm op2 : BitVec 3) (rt : BitVec 5) (e2 : Bool),
    s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧ featureAt s.regs .FEAT_IDST = false ∧
    featureAt s.regs .FEAT_AA32EL2 = false ∧ runVal (EL2Enabled ()) s = some e2 ∧
    runVal (HaveEL (el0TrapTarget e2 (Register.HCR_EL2.get s.regs))) s = some true ∧
    Register.__ThisInstr.get s.regs = mrsIdWord crm op2 rt ∧
    ∃ s', AArch64_SysRegRead 3 0 0 crm.toNat op2.toNat rt.toNat s = .error (.User (.Error_Undefined ())) s'

/-- C1 satisfiability (statement): some state meets every C1 hypothesis. -/
def IdRegMrsTrap_sat : Prop :=
  ∃ (s : State) (crm op2 : BitVec 3) (rt : BitVec 5) (e2 : Bool),
    s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧ featureAt s.regs .FEAT_IDST = true ∧
    featureAt s.regs .FEAT_AA32EL2 = false ∧ runVal (EL2Enabled ()) s = some e2 ∧
    runVal (HaveEL (el0TrapTarget e2 (Register.HCR_EL2.get s.regs))) s = some true ∧
    Register.__ThisInstr.get s.regs = mrsIdWord crm op2 rt

/-! ## Model assumption: the model's TLB is off

The named model assumption is Doug's `IsaWitness.Std.Cycle.ModelTlbDisabled` (`Std.Cycle.Defs`): the model's
`__tlb_enabled` switch is false, so every translation reads the current translation tables. `cfgAt s va = some c`
implies it (`ArchFactsProof.Tlb`, `modelTlbDisabled_of_cfgAt`), so C2 and C3, which say something only where
`cfgAt … = some …`, take it through `cfgAt`. -/

/-! ## C2: translation stability -/

/-- The model's implementation-choice switches (`Bank_Bool` entries named `*_IMPLEMENTED`, one per architecture
version and feature), which its feature queries consult. Generated from `Bank_Bool`: all 273 such entries. -/
def implementedLocs : List Loc :=
  [ .bBool .v9Ap4_IMPLEMENTED, .bBool .v9Ap3_IMPLEMENTED, .bBool .v9Ap2_IMPLEMENTED, .bBool .v9Ap1_IMPLEMENTED,
    .bBool .v9Ap0_IMPLEMENTED, .bBool .v8Ap9_IMPLEMENTED, .bBool .v8Ap8_IMPLEMENTED, .bBool .v8Ap7_IMPLEMENTED,
    .bBool .v8Ap6_IMPLEMENTED, .bBool .v8Ap5_IMPLEMENTED, .bBool .v8Ap4_IMPLEMENTED, .bBool .v8Ap3_IMPLEMENTED,
    .bBool .v8Ap2_IMPLEMENTED, .bBool .v8Ap1_IMPLEMENTED, .bBool .v8Ap0_IMPLEMENTED,
    .bBool .FEAT_TRBE_MPAM_IMPLEMENTED, .bBool .FEAT_TRBE_EXT_IMPLEMENTED, .bBool .FEAT_SYSREG128_IMPLEMENTED,
    .bBool .FEAT_SYSINSTR128_IMPLEMENTED, .bBool .FEAT_SVE_B16B16_IMPLEMENTED, .bBool .FEAT_SVE2p1_IMPLEMENTED,
    .bBool .FEAT_SME_F16F16_IMPLEMENTED, .bBool .FEAT_SME2p1_IMPLEMENTED, .bBool .FEAT_SEBEP_IMPLEMENTED,
    .bBool .FEAT_LVA3_IMPLEMENTED, .bBool .FEAT_LSE128_IMPLEMENTED, .bBool .FEAT_ITE_IMPLEMENTED,
    .bBool .FEAT_GCS_IMPLEMENTED, .bBool .FEAT_ETEv1p3_IMPLEMENTED, .bBool .FEAT_EBEP_IMPLEMENTED,
    .bBool .FEAT_D128_IMPLEMENTED, .bBool .FEAT_CHK_IMPLEMENTED, .bBool .FEAT_ABLE_IMPLEMENTED,
    .bBool .FEAT_SME2_IMPLEMENTED, .bBool .FEAT_MEC_IMPLEMENTED, .bBool .FEAT_BRBEv1p1_IMPLEMENTED,
    .bBool .FEAT_SME_I16I64_IMPLEMENTED, .bBool .FEAT_SME_FA64_IMPLEMENTED, .bBool .FEAT_SME_F64F64_IMPLEMENTED,
    .bBool .FEAT_SME_IMPLEMENTED, .bBool .FEAT_RME_IMPLEMENTED, .bBool .FEAT_ETEv1p2_IMPLEMENTED,
    .bBool .FEAT_BRBE_IMPLEMENTED, .bBool .FEAT_ETEv1p1_IMPLEMENTED, .bBool .FEAT_TRBE_IMPLEMENTED,
    .bBool .FEAT_TME_IMPLEMENTED, .bBool .FEAT_SVE_SM4_IMPLEMENTED, .bBool .FEAT_SVE_SHA3_IMPLEMENTED,
    .bBool .FEAT_SVE_PMULL128_IMPLEMENTED, .bBool .FEAT_SVE_BitPerm_IMPLEMENTED, .bBool .FEAT_SVE_AES_IMPLEMENTED,
    .bBool .FEAT_SVE2_IMPLEMENTED, .bBool .FEAT_ETE_IMPLEMENTED, .bBool .FEAT_DoPD_IMPLEMENTED,
    .bBool .FEAT_THE_IMPLEMENTED, .bBool .FEAT_SPMU_IMPLEMENTED, .bBool .FEAT_SPEv1p4_IMPLEMENTED,
    .bBool .FEAT_SPE_FDS_IMPLEMENTED, .bBool .FEAT_SPE_CRR_IMPLEMENTED, .bBool .FEAT_SPECRES2_IMPLEMENTED,
    .bBool .FEAT_S2POE_IMPLEMENTED, .bBool .FEAT_S2PIE_IMPLEMENTED, .bBool .FEAT_S1POE_IMPLEMENTED,
    .bBool .FEAT_S1PIE_IMPLEMENTED, .bBool .FEAT_RPRFM_IMPLEMENTED, .bBool .FEAT_RASv2_IMPLEMENTED,
    .bBool .FEAT_RASSAv2_IMPLEMENTED, .bBool .FEAT_PRFMSLC_IMPLEMENTED, .bBool .FEAT_PMUv3p9_IMPLEMENTED,
    .bBool .FEAT_PMUv3_SS_IMPLEMENTED, .bBool .FEAT_PMUv3_ICNTR_IMPLEMENTED, .bBool .FEAT_PMUv3_EDGE_IMPLEMENTED,
    .bBool .FEAT_PFAR_IMPLEMENTED, .bBool .FEAT_PCSRv8p9_IMPLEMENTED, .bBool .FEAT_MTE_TAGGED_FAR_IMPLEMENTED,
    .bBool .FEAT_MTE_STORE_ONLY_IMPLEMENTED, .bBool .FEAT_MTE_PERM_IMPLEMENTED,
    .bBool .FEAT_MTE_NO_ADDRESS_TAGS_IMPLEMENTED, .bBool .FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED,
    .bBool .FEAT_MTE_ASYNC_IMPLEMENTED, .bBool .FEAT_MTE_ASYM_FAULT_IMPLEMENTED, .bBool .FEAT_MTE4_IMPLEMENTED,
    .bBool .FEAT_LRCPC3_IMPLEMENTED, .bBool .FEAT_HAFT_IMPLEMENTED, .bBool .FEAT_FGT2_IMPLEMENTED,
    .bBool .FEAT_ECBHB_IMPLEMENTED, .bBool .FEAT_DoubleFault2_IMPLEMENTED, .bBool .FEAT_Debugv8p9_IMPLEMENTED,
    .bBool .FEAT_CSSC_IMPLEMENTED, .bBool .FEAT_CLRBHB_IMPLEMENTED, .bBool .FEAT_ANERR_IMPLEMENTED,
    .bBool .FEAT_AIE_IMPLEMENTED, .bBool .FEAT_ADERR_IMPLEMENTED, .bBool .FEAT_TIDCP1_IMPLEMENTED,
    .bBool .FEAT_TCR2_IMPLEMENTED, .bBool .FEAT_SPEv1p3_IMPLEMENTED, .bBool .FEAT_SCTLR2_IMPLEMENTED,
    .bBool .FEAT_PMUv3p8_IMPLEMENTED, .bBool .FEAT_PMUv3_TH_IMPLEMENTED, .bBool .FEAT_PMUv3_EXT64_IMPLEMENTED,
    .bBool .FEAT_NMI_IMPLEMENTED, .bBool .FEAT_MOPS_IMPLEMENTED, .bBool .FEAT_HBC_IMPLEMENTED,
    .bBool .FEAT_GICv3_NMI_IMPLEMENTED, .bBool .FEAT_Debugv8p8_IMPLEMENTED, .bBool .FEAT_CMOW_IMPLEMENTED,
    .bBool .FEAT_XS_IMPLEMENTED, .bBool .FEAT_WFxT_IMPLEMENTED, .bBool .FEAT_SPEv1p2_IMPLEMENTED,
    .bBool .FEAT_RPRES_IMPLEMENTED, .bBool .FEAT_PMUv3p7_IMPLEMENTED, .bBool .FEAT_PAN3_IMPLEMENTED,
    .bBool .FEAT_MTE3_IMPLEMENTED, .bBool .FEAT_LS64_V_IMPLEMENTED, .bBool .FEAT_LS64_ACCDATA_IMPLEMENTED,
    .bBool .FEAT_LS64_IMPLEMENTED, .bBool .FEAT_LPA2_IMPLEMENTED, .bBool .FEAT_HCX_IMPLEMENTED,
    .bBool .FEAT_EBF16_IMPLEMENTED, .bBool .FEAT_AFP_IMPLEMENTED, .bBool .FEAT_TWED_IMPLEMENTED,
    .bBool .FEAT_PAuth2_IMPLEMENTED, .bBool .FEAT_MTPMU_IMPLEMENTED, .bBool .FEAT_MPAMv1p1_IMPLEMENTED,
    .bBool .FEAT_MPAMv0p1_IMPLEMENTED, .bBool .FEAT_HPMN0_IMPLEMENTED, .bBool .FEAT_FGT_IMPLEMENTED,
    .bBool .FEAT_ECV_IMPLEMENTED, .bBool .FEAT_DGH_IMPLEMENTED, .bBool .FEAT_BF16_IMPLEMENTED,
    .bBool .FEAT_AMUv1p1_IMPLEMENTED, .bBool .FEAT_SSBS2_IMPLEMENTED, .bBool .FEAT_SSBS_IMPLEMENTED,
    .bBool .FEAT_SPECRES_IMPLEMENTED, .bBool .FEAT_SB_IMPLEMENTED, .bBool .FEAT_RNG_TRAP_IMPLEMENTED,
    .bBool .FEAT_RNG_IMPLEMENTED, .bBool .FEAT_PMUv3p5_IMPLEMENTED, .bBool .FEAT_MTE2_IMPLEMENTED,
    .bBool .FEAT_MTE_IMPLEMENTED, .bBool .FEAT_GTG_IMPLEMENTED, .bBool .FEAT_FlagM2_IMPLEMENTED,
    .bBool .FEAT_FRINTTS_IMPLEMENTED, .bBool .FEAT_ExS_IMPLEMENTED, .bBool .FEAT_EVT_IMPLEMENTED,
    .bBool .FEAT_E0PD_IMPLEMENTED, .bBool .FEAT_DPB2_IMPLEMENTED, .bBool .FEAT_CSV3_IMPLEMENTED,
    .bBool .FEAT_CSV2_IMPLEMENTED, .bBool .FEAT_BTI_IMPLEMENTED, .bBool .FEAT_TTST_IMPLEMENTED,
    .bBool .FEAT_TTL_IMPLEMENTED, .bBool .FEAT_TRF_IMPLEMENTED, .bBool .FEAT_TLBIRANGE_IMPLEMENTED,
    .bBool .FEAT_TLBIOS_IMPLEMENTED, .bBool .FEAT_SEL2_IMPLEMENTED, .bBool .FEAT_S2FWB_IMPLEMENTED,
    .bBool .FEAT_RASv1p1_IMPLEMENTED, .bBool .FEAT_RASSAv1p1_IMPLEMENTED, .bBool .FEAT_PMUv3p4_IMPLEMENTED,
    .bBool .FEAT_NV2_IMPLEMENTED, .bBool .FEAT_LSE2_IMPLEMENTED, .bBool .FEAT_LRCPC2_IMPLEMENTED,
    .bBool .FEAT_IDST_IMPLEMENTED, .bBool .FEAT_FlagM_IMPLEMENTED, .bBool .FEAT_FHM_IMPLEMENTED,
    .bBool .FEAT_DoubleFault_IMPLEMENTED, .bBool .FEAT_DotProd_IMPLEMENTED, .bBool .FEAT_Debugv8p4_IMPLEMENTED,
    .bBool .FEAT_DIT_IMPLEMENTED, .bBool .FEAT_CNTSC_IMPLEMENTED, .bBool .FEAT_BBM_IMPLEMENTED,
    .bBool .FEAT_AMUv1_IMPLEMENTED, .bBool .FEAT_SPEv1p1_IMPLEMENTED, .bBool .FEAT_PAuth_IMPLEMENTED,
    .bBool .FEAT_PACQARMA5_IMPLEMENTED, .bBool .FEAT_PACQARMA3_IMPLEMENTED, .bBool .FEAT_PACIMP_IMPLEMENTED,
    .bBool .FEAT_NV_IMPLEMENTED, .bBool .FEAT_LRCPC_IMPLEMENTED, .bBool .FEAT_JSCVT_IMPLEMENTED,
    .bBool .FEAT_FPACCOMBINE_IMPLEMENTED, .bBool .FEAT_FPAC_IMPLEMENTED, .bBool .FEAT_FCMA_IMPLEMENTED,
    .bBool .FEAT_EPAC_IMPLEMENTED, .bBool .FEAT_CONSTPACFIELD_IMPLEMENTED, .bBool .FEAT_CCIDX_IMPLEMENTED,
    .bBool .FEAT_XNX_IMPLEMENTED, .bBool .FEAT_VPIPT_IMPLEMENTED, .bBool .FEAT_UAO_IMPLEMENTED,
    .bBool .FEAT_TTCNP_IMPLEMENTED, .bBool .FEAT_SVE_IMPLEMENTED, .bBool .FEAT_SPE_IMPLEMENTED,
    .bBool .FEAT_SM4_IMPLEMENTED, .bBool .FEAT_SM3_IMPLEMENTED, .bBool .FEAT_SHA512_IMPLEMENTED,
    .bBool .FEAT_SHA3_IMPLEMENTED, .bBool .FEAT_RAS_IMPLEMENTED, .bBool .FEAT_PCSRv8p2_IMPLEMENTED,
    .bBool .FEAT_PAN2_IMPLEMENTED, .bBool .FEAT_MPAM_IMPLEMENTED, .bBool .FEAT_LVA_IMPLEMENTED,
    .bBool .FEAT_LSMAOC_IMPLEMENTED, .bBool .FEAT_LPA_IMPLEMENTED, .bBool .FEAT_IESB_IMPLEMENTED,
    .bBool .FEAT_I8MM_IMPLEMENTED, .bBool .FEAT_HPDS2_IMPLEMENTED, .bBool .FEAT_FP16_IMPLEMENTED,
    .bBool .FEAT_F64MM_IMPLEMENTED, .bBool .FEAT_F32MM_IMPLEMENTED, .bBool .FEAT_EDHSR_IMPLEMENTED,
    .bBool .FEAT_Debugv8p2_IMPLEMENTED, .bBool .FEAT_DPB_IMPLEMENTED, .bBool .FEAT_ASMv8p2_IMPLEMENTED,
    .bBool .FEAT_AA32I8MM_IMPLEMENTED, .bBool .FEAT_AA32HPD_IMPLEMENTED, .bBool .FEAT_AA32BF16_IMPLEMENTED,
    .bBool .FEAT_VMID16_IMPLEMENTED, .bBool .FEAT_VHE_IMPLEMENTED, .bBool .FEAT_RDM_IMPLEMENTED,
    .bBool .FEAT_PMUv3p1_IMPLEMENTED, .bBool .FEAT_PAN_IMPLEMENTED, .bBool .FEAT_LSE_IMPLEMENTED,
    .bBool .FEAT_LOR_IMPLEMENTED, .bBool .FEAT_HPDS_IMPLEMENTED, .bBool .FEAT_HAFDBS_IMPLEMENTED,
    .bBool .FEAT_Debugv8p1_IMPLEMENTED, .bBool .FEAT_CRC32_IMPLEMENTED, .bBool .FEAT_nTLBPA_IMPLEMENTED,
    .bBool .FEAT_TRC_SR_IMPLEMENTED, .bBool .FEAT_TRC_EXT_IMPLEMENTED, .bBool .FEAT_SHA256_IMPLEMENTED,
    .bBool .FEAT_SHA1_IMPLEMENTED, .bBool .FEAT_PMUv3_EXT32_IMPLEMENTED, .bBool .FEAT_PMUv3_EXT_IMPLEMENTED,
    .bBool .FEAT_PMUv3_IMPLEMENTED, .bBool .FEAT_PMULL_IMPLEMENTED, .bBool .FEAT_PCSRv8_IMPLEMENTED,
    .bBool .FEAT_IVIPT_IMPLEMENTED, .bBool .FEAT_GICv4p1_IMPLEMENTED, .bBool .FEAT_GICv4_IMPLEMENTED,
    .bBool .FEAT_GICv3p1_IMPLEMENTED, .bBool .FEAT_GICv3_TDIR_IMPLEMENTED, .bBool .FEAT_GICv3_LEGACY_IMPLEMENTED,
    .bBool .FEAT_GICv3_IMPLEMENTED, .bBool .FEAT_FP_IMPLEMENTED, .bBool .FEAT_ETS2_IMPLEMENTED,
    .bBool .FEAT_ETMv4p6_IMPLEMENTED, .bBool .FEAT_ETMv4p5_IMPLEMENTED, .bBool .FEAT_ETMv4p4_IMPLEMENTED,
    .bBool .FEAT_ETMv4p3_IMPLEMENTED, .bBool .FEAT_ETMv4p2_IMPLEMENTED, .bBool .FEAT_ETMv4p1_IMPLEMENTED,
    .bBool .FEAT_ETMv4_IMPLEMENTED, .bBool .FEAT_DoubleLock_IMPLEMENTED, .bBool .FEAT_CSV2_3_IMPLEMENTED,
    .bBool .FEAT_CSV2_2_IMPLEMENTED, .bBool .FEAT_CSV2_1p2_IMPLEMENTED, .bBool .FEAT_CSV2_1p1_IMPLEMENTED,
    .bBool .FEAT_AdvSIMD_IMPLEMENTED, .bBool .FEAT_AES_IMPLEMENTED, .bBool .FEAT_EL3_IMPLEMENTED,
    .bBool .FEAT_EL2_IMPLEMENTED, .bBool .FEAT_EL1_IMPLEMENTED, .bBool .FEAT_EL0_IMPLEMENTED,
    .bBool .FEAT_AA64EL3_IMPLEMENTED, .bBool .FEAT_AA64EL2_IMPLEMENTED, .bBool .FEAT_AA64EL1_IMPLEMENTED,
    .bBool .FEAT_AA64EL0_IMPLEMENTED, .bBool .FEAT_AA32EL3_IMPLEMENTED, .bBool .FEAT_AA32EL2_IMPLEMENTED,
    .bBool .FEAT_AA32EL1_IMPLEMENTED, .bBool .FEAT_AA32EL0_IMPLEMENTED ]

/-- The register locations EL0 stage-1 translation depends on (`cfgAt`): the translation regime and stage
selection (`HCR_EL2`, `SCR_EL3`), the translation controls of both regimes (`TCR`, `TCR2`, `TTBR0/1`, `SCTLR`,
`SCTLR2`, `MAIR`, permission indirection `PIR`/`PIRE0`), the implemented-feature and memory-model ID state
(`FeatureImpl`, `VariantImplemented`, `ID_AA64MMFR0..3_EL1`), and the model's TLB switch.

C2 register list amended by Doug 2026-12-09: also the model's TTBR alias storage (`TTBR0_NS`, `TTBR1_NS`,
`TTBR0_S`, `TTBR1_S`; `TTBR0_EL1_read` and friends merge them over the architectural registers), the
implementation parameters `__supported_pa_size`, `__impdef_TG0`/`__impdef_TG1` and `__block_bbm_implemented`,
`HCRX_EL2`, `MAIR2_EL1`/`MAIR2_EL2`, the `*_IMPLEMENTED` switches (`implementedLocs`), and the EL3 and AArch32
controls the regime and endianness queries read (`TCR_EL3`, `SCTLR_EL3`, `MAIR_EL3`, `TTBR0_EL3`, `NSACR`, `_HCR`,
`SCR`).

C2 list: PSTATE.EL/nRW and HTTBR added by Doug 2026-12-09. The regime query reads the current Exception level
(`CurrentSecurityState` is the security state at `PSTATE.EL`) and the execution state (`PSTATE.nRW`); only these
two fields of `PSTATE` are listed, not all of it. `HTTBR` is the model's alias storage for the base address of
`TTBR0_EL2` (`TTBR0_EL2_read` merges `HTTBR[47:1]` in unconditionally), used by the EL2&0 regime.
A deliberate over-approximation: the C2 proof obligation `CfgAtControlLocal` checks that `cfgAt` reads
nothing else. -/
def translationControlLocs : List Loc :=
  [ .bBitVec_64 .HCR_EL2, .bBitVec_64 .SCR_EL3,
    .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR2_EL1, .bBitVec_64 .TCR2_EL2,
    .bBitVec_128 ._TTBR0_EL1, .bBitVec_128 ._TTBR1_EL1, .bBitVec_128 ._TTBR0_EL2, .bBitVec_128 .TTBR1_EL2,
    .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2,
    .bBitVec_64 .MAIR_EL1, .bBitVec_64 .MAIR_EL2,
    .bBitVec_64 .PIR_EL1, .bBitVec_64 .PIRE0_EL1, .bBitVec_64 .PIR_EL2, .bBitVec_64 .PIRE0_EL2,
    .bBitVec_64 .ID_AA64MMFR0_EL1, .bBitVec_64 .ID_AA64MMFR1_EL1, .bBitVec_64 .ID_AA64MMFR2_EL1,
    .bBitVec_64 .ID_AA64MMFR3_EL1,
    .field .FeatureImpl, .field .VariantImplemented,
    .bBool .__tlb_enabled,
    .bBitVec_64 .TTBR0_NS, .bBitVec_64 .TTBR1_NS, .bBitVec_64 .TTBR0_S, .bBitVec_64 .TTBR1_S,
    .bInt .__supported_pa_size, .bBitVec_2 .__impdef_TG0, .bBitVec_2 .__impdef_TG1,
    .bInt .__block_bbm_implemented,
    .bBitVec_64 .HCRX_EL2, .bBitVec_64 .MAIR2_EL1, .bBitVec_64 .MAIR2_EL2,
    .bBitVec_64 .TCR_EL3, .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .MAIR_EL3, .bBitVec_64 .TTBR0_EL3,
    .bBitVec_32 .NSACR, .bBitVec_32 ._HCR, .bBitVec_32 .SCR,
    .pstate .EL, .pstate .nRW, .bBitVec_64 .HTTBR ] ++ implementedLocs

/-- No translation-table byte the EL0 walk of `va` reads in `s` differs in `s'` (for every access kind). -/
def TableBytesAgree (s s' : State) (va : BitVec 64) : Prop :=
  ∀ (c : Cfg) (acc : Access), cfgAt s va = some c →
    AgreeOn (translate c (memOf s) acc va).reads (memOf s) (memOf s')

/-- **C2a** (register locality of the configuration). States agreeing on `translationControlLocs` select the same
configuration for every `va`. -/
def CfgAtControlLocal : Prop :=
  ∀ (s s' : State) (va : BitVec 64), Agree translationControlLocs s.regs s'.regs → cfgAt s' va = cfgAt s va

/-- **C2** (translation stability). If no translation-control register and no translation-table byte of `va`'s
walk differs between `s` and `s'`, then `va` has the same configuration, every EL0 translation of `va` (any access
kind; the allowed results, the reads, the leaf and the hardware update) is the same, and so are the EL0 read,
fetch and write views. -/
def TranslationStable : Prop :=
  ∀ (s s' : State) (va : BitVec 64),
    Agree translationControlLocs s.regs s'.regs → TableBytesAgree s s' va →
    cfgAt s' va = cfgAt s va ∧
    (∀ (c : Cfg) (acc : Access), cfgAt s va = some c →
      translate c (memOf s') acc va = translate c (memOf s) acc va) ∧
    el0ReadPA? s' va = el0ReadPA? s va ∧ el0FetchPA? s' va = el0FetchPA? s va ∧
    el0Write? s' va = el0Write? s va

/-- C2 negative control (statement): a single changed leaf-descriptor byte, everything else equal, changes the
translation of `va` (the table-byte hypothesis cannot be dropped). -/
def TranslationStable_needsTables : Prop :=
  ∃ (s s' : State) (va : BitVec 64) (c : Cfg),
    s'.regs = s.regs ∧ cfgAt s va = some c ∧ el0ReadPA? s va ≠ none ∧ el0ReadPA? s' va ≠ el0ReadPA? s va

/-- C2 satisfiability (statement): an in-scope EL0 read (configuration and a successful translation exist). -/
def TranslationStable_sat : Prop :=
  ∃ (s : State) (va : BitVec 64) (pa : Nat), el0ReadPA? s va = some pa

/-- C2a satisfiability of the full hypothesis set (Doug's rule, 2026-12-09): two states with different registers
that agree on `translationControlLocs`, where some `va` has a configuration. -/
def CfgAtControlLocal_satFull : Prop :=
  ∃ (s s' : State) (va : BitVec 64) (c : Cfg),
    Agree translationControlLocs s.regs s'.regs ∧ s'.regs ≠ s.regs ∧ cfgAt s va = some c

/-- C2 satisfiability of the full hypothesis set (Doug's rule, 2026-12-09): two states with different registers
and different memory that agree on `translationControlLocs` and on every table byte of `va`'s walk, where the EL0
read of `va` translates. -/
def TranslationStable_satFull : Prop :=
  ∃ (s s' : State) (va : BitVec 64) (pa : Nat),
    Agree translationControlLocs s.regs s'.regs ∧ TableBytesAgree s s' va ∧
    s'.regs ≠ s.regs ∧ s'.mem ≠ s.mem ∧ el0ReadPA? s va = some pa

/-! ## C3: hardware access-flag / dirty-state updates -/

/-- **C3a** (an update is a flag update of the descriptor read). Any allowed result of any EL0 translation
updates, if at all, the 8-byte-aligned leaf descriptor the walk read, from the value it read, changing only AF
(bit 10: set, and only when hardware AF management is on) and AP[2] (bit 7: cleared, and only for a write to a
DBM-writable descriptor). Combines `UpdateIsFlags` (proved, `Translate.Proof.PropsWalk.updateIsFlags`) with
alignment. -/
def WalkUpdateIsFlags : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) (alt : Alt) (u : LeafUpdate),
    alt ∈ (translate c m acc va).alts → alt.update = some u →
      u.addr % 8 = 0 ∧ u.addr ∈ (translate c m acc va).reads ∧ u.old = readDesc m c.ee u.addr ∧
      ∃ af db, (af = true → c.ha = true) ∧ (db = true → acc.write = true ∧ c.dbmWritable u.old.toNat = true) ∧
        leafUpdate u.addr u.old af db = some u

/-- Applying an update changes memory only at the descriptor's 8 bytes. -/
def UpdateBytesFrame : Prop :=
  ∀ (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (u : LeafUpdate) (x : Nat),
    (x < u.addr ∨ u.addr + 8 ≤ x) → (applyUpdate ee m (some u)).get? x = m.get? x

/-- The two VA halves of one state share the walk controls an update depends on (regime, endianness, hardware
AF / dirty management). -/
def CfgAtSharedWalkControls : Prop :=
  ∀ (s : State) (va va' : BitVec 64) (c c' : Cfg), cfgAt s va = some c → cfgAt s va' = some c' →
    c.regime = c'.regime ∧ c.ee = c'.ee ∧ c.ha = c'.ha ∧ c.hd = c'.hd

/-- Satisfiability of the full hypothesis set of `CfgAtSharedWalkControls` (Doug's rule, 2026-12-09): one state
gives a configuration to a VA in each half (bit 55 differs). -/
def CfgAtSharedWalkControls_satFull : Prop :=
  ∃ (s : State) (va va' : BitVec 64) (c c' : Cfg),
    cfgAt s va = some c ∧ cfgAt s va' = some c' ∧ va.getLsbD 55 ≠ va'.getLsbD 55

/-- **C3** (EL0 reads outside descriptor memory are unaffected). Let `s'` be `s` after the hardware update `u` of
some allowed result of some EL0 translation (of `va'`, any access kind, faulting results included), registers
unchanged. An EL0 data read of `x` whose physical address is not one of `u`'s 8 descriptor bytes reaches the same
physical address and reads the same byte. -/
def WalkUpdatePreservesEl0Read : Prop :=
  ∀ (s s' : State) (va' x : BitVec 64) (acc' : Access) (c' : Cfg) (alt : Alt) (u : LeafUpdate),
    cfgAt s va' = some c' → alt ∈ (translate c' (memOf s) acc' va').alts → alt.update = some u →
    s'.regs = s.regs → s'.mem = applyUpdate c'.ee s.mem (some u) →
    (∀ pa, el0ReadPA? s x = some pa → ∀ i < 8, pa ≠ u.addr + i) →
    el0ReadPA? s' x = el0ReadPA? s x ∧ el0ReadByte? s' x = el0ReadByte? s x

/-- C3 negative control (statement): a read whose physical address is one of the updated descriptor bytes (a page
mapping its own leaf) can read a different byte after the update. -/
def WalkUpdatePreservesEl0Read_needsDisjoint : Prop :=
  ∃ (s s' : State) (va' x : BitVec 64) (acc' : Access) (c' : Cfg) (alt : Alt) (u : LeafUpdate),
    cfgAt s va' = some c' ∧ alt ∈ (translate c' (memOf s) acc' va').alts ∧ alt.update = some u ∧
    s'.regs = s.regs ∧ s'.mem = applyUpdate c'.ee s.mem (some u) ∧
    el0ReadByte? s' x ≠ el0ReadByte? s x

/-- C3 satisfiability (statement): a translation that performs a hardware update (AF clear, `HA` on). -/
def WalkUpdate_sat : Prop :=
  ∃ (s : State) (va : BitVec 64) (c : Cfg) (acc : Access) (alt : Alt) (u : LeafUpdate),
    cfgAt s va = some c ∧ alt ∈ (translate c (memOf s) acc va).alts ∧ alt.update = some u

/-- C3 satisfiability of the full hypothesis set (Doug's rule, 2026-12-09): an update that changes the
descriptor, the state after it, and an EL0 read that translates to a physical address outside the 8 updated
bytes. -/
def WalkUpdatePreservesEl0Read_satFull : Prop :=
  ∃ (s s' : State) (va' x : BitVec 64) (acc' : Access) (c' : Cfg) (alt : Alt) (u : LeafUpdate) (pa : Nat),
    cfgAt s va' = some c' ∧ alt ∈ (translate c' (memOf s) acc' va').alts ∧ alt.update = some u ∧
    s'.regs = s.regs ∧ s'.mem = applyUpdate c'.ee s.mem (some u) ∧
    (∀ pa, el0ReadPA? s x = some pa → ∀ i < 8, pa ≠ u.addr + i) ∧
    u.new ≠ u.old ∧ el0ReadPA? s x = some pa

end IsaWitness.Std.ArchFacts
