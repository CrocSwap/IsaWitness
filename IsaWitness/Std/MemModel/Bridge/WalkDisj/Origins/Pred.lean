/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Disjoint
public import IsaWitness.Std.MemModel.Bridge.ExecRun
public import IsaWitness.Std.MemModel.Bridge.MemReify
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
/-!
# D2731: `Orig A B` — event-origin invariant (`ClsTouchesEl0 ∧ TTWWritesInWalk`) over `machineTop`

`Orig A B p`: `p` is `MemReify`, and whenever `A s m_ref u` holds (linking hardware execution state
`u` to initial EL0 state `s` and shadow trace memory `m_ref`) AND `Side armCls u.mem m_ref` holds
on the events appended by `p u`:
1. Every classified (`armCls`) event in `newEvents u (p u)` touches only `IsEl0ReadByte s` bytes
   (`ClsTouchesEl0 s`), and every valued `.AK_ttw` write writes only `IsWalkByte s` bytes
   (`TTWWritesInWalk s`);
2. Every normal return `p u = .ok a t` lands in `B s (replayWrites (newEvents u (p u)) m_ref) t`;
3. `SPESampleInFlight = false` (`Idle`) is preserved on both normal and exceptional exits.

No `AdequateSail` and no `m' = x.mem` assumption is used anywhere.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-! ## Shadow-memory `TakenMem` and inline `OriginInScope` (zero `ModelIface` imports) -/

/-- Shadow trace memory `m` satisfies `TakenInv` relative to initial state `s`. -/
def TakenMem (s : State) (m : Mem) : Prop := TakenInv s { s with mem := m }

theorem takenMem_refl (s : State) : TakenMem s s.mem :=
  ⟨rfl, fun _ hne => absurd rfl hne, fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, Or.inr rfl⟩, fun _ h => h⟩

theorem side_append {cls : AccCls} : ∀ (a b : List Sail.ConcurrencyInterfaceV1.Event) (m1 m2 : Mem),
    Side cls m1 m2 (a ++ b) ↔
      Side cls m1 m2 a ∧ Side cls (replayWrites a m1) (replayWrites a m2) b
  | [], b, m1, m2 => by simp [Side, replayWrites]
  | e :: a, b, m1, m2 => by
    simp only [List.cons_append, Side]
    rw [side_append a b]
    simp [replayWrites, and_assoc]

/-- In-scope EL0 stage-1 translation access kinds (GPR, IFETCH, ASIMD, SVE). -/
def OriginTranslateKind (k : AccessType) : Prop :=
  k = .AccessType_GPR ∨ k = .AccessType_IFETCH ∨ k = .AccessType_ASIMD ∨ k = .AccessType_SVE

/-- Inline EL0 stage-1 translation scope predicate, built purely from `Arch.Interface.Translate`
and `ArmFull` (exact 14 field names and types of `InScopeV2`, zero `ModelIface` imports). -/
structure OriginInScope (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : OriginTranslateKind acc.acctype
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false
  s1on : runVal (AArch64_S1Enabled c.regime acc.acctype) s = some true
  execEL0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  curSS : runVal (CurrentSecurityState ()) s = some acc.ss
  noSPE : Register.SPESampleInFlight.get s.regs = false
  debugQuiet : (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) s = some false
  descMem : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧
    (a + i) >>> 16 ≠ UART_BASE.toNat


/-! ## Finite EL0-frozen control register banks -/

def inOriginBank64 : Bank_BitVec_64 → Bool
  | .HCR_EL2 | .SCR_EL3 | .TCR_EL1 | .TCR_EL2 | .TCR2_EL1 | .TCR2_EL2
  | .SCTLR_EL1 | .SCTLR_EL2 | .SCTLR2_EL1 | .SCTLR2_EL2
  | .MAIR_EL1 | .MAIR_EL2 | .PIR_EL1 | .PIRE0_EL1 | .PIR_EL2 | .PIRE0_EL2
  | .ID_AA64MMFR0_EL1 | .ID_AA64MMFR1_EL1 | .ID_AA64MMFR2_EL1 | .ID_AA64MMFR3_EL1
  | .TTBR0_NS | .TTBR1_NS | .TTBR0_S | .TTBR1_S
  | .HCRX_EL2 | .MAIR2_EL1 | .MAIR2_EL2
  | .TCR_EL3 | .SCTLR_EL3 | .MAIR_EL3 | .TTBR0_EL3 | .HTTBR | .VTCR_EL2 | .VTTBR
  | .MDSCR_EL1
  | .MPAM0_EL1 | ._MPAM1_EL1 | .MPAM2_EL2 | ._MPAM3_EL3 | .MPAMHCR_EL2 | .MPAMIDR_EL1
  | .MPAMSM_EL1 | .MPAMVPM0_EL2 | .MPAMVPM1_EL2 | .MPAMVPM2_EL2 | .MPAMVPM3_EL2
  | .MPAMVPM4_EL2 | .MPAMVPM5_EL2 | .MPAMVPM6_EL2 | .MPAMVPM7_EL2
  | .MPAMVPMV_EL2
  | .MECID_P0_EL2 | .MECID_P1_EL2 | .VMECID_P_EL2
  | .MECID_A0_EL2 | .MECID_A1_EL2 | .VMECID_A_EL2 | .MECID_RL_A_EL3
  | .MAIR2_EL3 | .PIR_EL3 | .SCTLR2_EL3
  | .POR_EL1 | .POR_EL2 | .POR_EL3
  | .OSLSR_EL1 | .OSDLR_EL1 | .MDCR_EL2 | .MDCR_EL3
  | ._SDER32_EL3 | .SDER32_EL2 | .DBGPRCR_EL1
  | .PMBLIMITR_EL1 => true
  | _ => false

def inOriginBank128 : Bank_BitVec_128 → Bool
  | ._TTBR0_EL1 | ._TTBR1_EL1 | ._TTBR0_EL2 | .TTBR1_EL2 | ._VTTBR_EL2 => true
  | _ => false

def inOriginBank32 : Bank_BitVec_32 → Bool
  | .NSACR | ._HCR | .SCR | ._DBGPRCR | ._DBGOSDLR | .GICC_CTLR => true
  | _ => false

def inOriginBank2 : Bank_BitVec_2 → Bool
  | .__impdef_TG0 | .__impdef_TG1 => true
  | _ => false

def inOriginBankInt : Bank_Int → Bool
  | .__supported_pa_size | .__block_bbm_implemented => true
  | _ => false

def inOriginBankBool : Bank_Bool → Bool
  | .__tlb_enabled | .SPESampleInFlight | .__apply_effective_shareability | .v9Ap4_IMPLEMENTED | .v9Ap3_IMPLEMENTED | .v9Ap2_IMPLEMENTED | .v9Ap1_IMPLEMENTED | .v9Ap0_IMPLEMENTED | .v8Ap9_IMPLEMENTED | .v8Ap8_IMPLEMENTED | .v8Ap7_IMPLEMENTED | .v8Ap6_IMPLEMENTED | .v8Ap5_IMPLEMENTED | .v8Ap4_IMPLEMENTED | .v8Ap3_IMPLEMENTED | .v8Ap2_IMPLEMENTED | .v8Ap1_IMPLEMENTED | .v8Ap0_IMPLEMENTED | .FEAT_TRBE_MPAM_IMPLEMENTED | .FEAT_TRBE_EXT_IMPLEMENTED | .FEAT_SYSREG128_IMPLEMENTED | .FEAT_SYSINSTR128_IMPLEMENTED | .FEAT_SVE_B16B16_IMPLEMENTED | .FEAT_SVE2p1_IMPLEMENTED | .FEAT_SME_F16F16_IMPLEMENTED | .FEAT_SME2p1_IMPLEMENTED | .FEAT_SEBEP_IMPLEMENTED | .FEAT_LVA3_IMPLEMENTED | .FEAT_LSE128_IMPLEMENTED | .FEAT_ITE_IMPLEMENTED | .FEAT_GCS_IMPLEMENTED | .FEAT_ETEv1p3_IMPLEMENTED | .FEAT_EBEP_IMPLEMENTED | .FEAT_D128_IMPLEMENTED | .FEAT_CHK_IMPLEMENTED | .FEAT_ABLE_IMPLEMENTED | .FEAT_SME2_IMPLEMENTED | .FEAT_MEC_IMPLEMENTED | .FEAT_BRBEv1p1_IMPLEMENTED | .FEAT_SME_I16I64_IMPLEMENTED | .FEAT_SME_FA64_IMPLEMENTED | .FEAT_SME_F64F64_IMPLEMENTED | .FEAT_SME_IMPLEMENTED | .FEAT_RME_IMPLEMENTED | .FEAT_ETEv1p2_IMPLEMENTED | .FEAT_BRBE_IMPLEMENTED | .FEAT_ETEv1p1_IMPLEMENTED | .FEAT_TRBE_IMPLEMENTED | .FEAT_TME_IMPLEMENTED | .FEAT_SVE_SM4_IMPLEMENTED | .FEAT_SVE_SHA3_IMPLEMENTED | .FEAT_SVE_PMULL128_IMPLEMENTED | .FEAT_SVE_BitPerm_IMPLEMENTED | .FEAT_SVE_AES_IMPLEMENTED | .FEAT_SVE2_IMPLEMENTED | .FEAT_ETE_IMPLEMENTED | .FEAT_DoPD_IMPLEMENTED | .FEAT_THE_IMPLEMENTED | .FEAT_SPMU_IMPLEMENTED | .FEAT_SPEv1p4_IMPLEMENTED | .FEAT_SPE_FDS_IMPLEMENTED | .FEAT_SPE_CRR_IMPLEMENTED | .FEAT_SPECRES2_IMPLEMENTED | .FEAT_S2POE_IMPLEMENTED | .FEAT_S2PIE_IMPLEMENTED | .FEAT_S1POE_IMPLEMENTED | .FEAT_S1PIE_IMPLEMENTED | .FEAT_RPRFM_IMPLEMENTED | .FEAT_RASv2_IMPLEMENTED | .FEAT_RASSAv2_IMPLEMENTED | .FEAT_PRFMSLC_IMPLEMENTED | .FEAT_PMUv3p9_IMPLEMENTED | .FEAT_PMUv3_SS_IMPLEMENTED | .FEAT_PMUv3_ICNTR_IMPLEMENTED | .FEAT_PMUv3_EDGE_IMPLEMENTED | .FEAT_PFAR_IMPLEMENTED | .FEAT_PCSRv8p9_IMPLEMENTED | .FEAT_MTE_TAGGED_FAR_IMPLEMENTED | .FEAT_MTE_STORE_ONLY_IMPLEMENTED | .FEAT_MTE_PERM_IMPLEMENTED | .FEAT_MTE_NO_ADDRESS_TAGS_IMPLEMENTED | .FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED | .FEAT_MTE_ASYNC_IMPLEMENTED | .FEAT_MTE_ASYM_FAULT_IMPLEMENTED | .FEAT_MTE4_IMPLEMENTED | .FEAT_LRCPC3_IMPLEMENTED | .FEAT_HAFT_IMPLEMENTED | .FEAT_FGT2_IMPLEMENTED | .FEAT_ECBHB_IMPLEMENTED | .FEAT_DoubleFault2_IMPLEMENTED | .FEAT_Debugv8p9_IMPLEMENTED | .FEAT_CSSC_IMPLEMENTED | .FEAT_CLRBHB_IMPLEMENTED | .FEAT_ANERR_IMPLEMENTED | .FEAT_AIE_IMPLEMENTED | .FEAT_ADERR_IMPLEMENTED | .FEAT_TIDCP1_IMPLEMENTED | .FEAT_TCR2_IMPLEMENTED | .FEAT_SPEv1p3_IMPLEMENTED | .FEAT_SCTLR2_IMPLEMENTED | .FEAT_PMUv3p8_IMPLEMENTED | .FEAT_PMUv3_TH_IMPLEMENTED | .FEAT_PMUv3_EXT64_IMPLEMENTED | .FEAT_NMI_IMPLEMENTED | .FEAT_MOPS_IMPLEMENTED | .FEAT_HBC_IMPLEMENTED | .FEAT_GICv3_NMI_IMPLEMENTED | .FEAT_Debugv8p8_IMPLEMENTED | .FEAT_CMOW_IMPLEMENTED | .FEAT_XS_IMPLEMENTED | .FEAT_WFxT_IMPLEMENTED | .FEAT_SPEv1p2_IMPLEMENTED | .FEAT_RPRES_IMPLEMENTED | .FEAT_PMUv3p7_IMPLEMENTED | .FEAT_PAN3_IMPLEMENTED | .FEAT_MTE3_IMPLEMENTED | .FEAT_LS64_V_IMPLEMENTED | .FEAT_LS64_ACCDATA_IMPLEMENTED | .FEAT_LS64_IMPLEMENTED | .FEAT_LPA2_IMPLEMENTED | .FEAT_HCX_IMPLEMENTED | .FEAT_EBF16_IMPLEMENTED | .FEAT_AFP_IMPLEMENTED | .FEAT_TWED_IMPLEMENTED | .FEAT_PAuth2_IMPLEMENTED | .FEAT_MTPMU_IMPLEMENTED | .FEAT_MPAMv1p1_IMPLEMENTED | .FEAT_MPAMv0p1_IMPLEMENTED | .FEAT_HPMN0_IMPLEMENTED | .FEAT_FGT_IMPLEMENTED | .FEAT_ECV_IMPLEMENTED | .FEAT_DGH_IMPLEMENTED | .FEAT_BF16_IMPLEMENTED | .FEAT_AMUv1p1_IMPLEMENTED | .FEAT_SSBS2_IMPLEMENTED | .FEAT_SSBS_IMPLEMENTED | .FEAT_SPECRES_IMPLEMENTED | .FEAT_SB_IMPLEMENTED | .FEAT_RNG_TRAP_IMPLEMENTED | .FEAT_RNG_IMPLEMENTED | .FEAT_PMUv3p5_IMPLEMENTED | .FEAT_MTE2_IMPLEMENTED | .FEAT_MTE_IMPLEMENTED | .FEAT_GTG_IMPLEMENTED | .FEAT_FlagM2_IMPLEMENTED | .FEAT_FRINTTS_IMPLEMENTED | .FEAT_ExS_IMPLEMENTED | .FEAT_EVT_IMPLEMENTED | .FEAT_E0PD_IMPLEMENTED | .FEAT_DPB2_IMPLEMENTED | .FEAT_CSV3_IMPLEMENTED | .FEAT_CSV2_IMPLEMENTED | .FEAT_BTI_IMPLEMENTED | .FEAT_TTST_IMPLEMENTED | .FEAT_TTL_IMPLEMENTED | .FEAT_TRF_IMPLEMENTED | .FEAT_TLBIRANGE_IMPLEMENTED | .FEAT_TLBIOS_IMPLEMENTED | .FEAT_SEL2_IMPLEMENTED | .FEAT_S2FWB_IMPLEMENTED | .FEAT_RASv1p1_IMPLEMENTED | .FEAT_RASSAv1p1_IMPLEMENTED | .FEAT_PMUv3p4_IMPLEMENTED | .FEAT_NV2_IMPLEMENTED | .FEAT_LSE2_IMPLEMENTED | .FEAT_LRCPC2_IMPLEMENTED | .FEAT_IDST_IMPLEMENTED | .FEAT_FlagM_IMPLEMENTED | .FEAT_FHM_IMPLEMENTED | .FEAT_DoubleFault_IMPLEMENTED | .FEAT_DotProd_IMPLEMENTED | .FEAT_Debugv8p4_IMPLEMENTED | .FEAT_DIT_IMPLEMENTED | .FEAT_CNTSC_IMPLEMENTED | .FEAT_BBM_IMPLEMENTED | .FEAT_AMUv1_IMPLEMENTED | .FEAT_SPEv1p1_IMPLEMENTED | .FEAT_PAuth_IMPLEMENTED | .FEAT_PACQARMA5_IMPLEMENTED | .FEAT_PACQARMA3_IMPLEMENTED | .FEAT_PACIMP_IMPLEMENTED | .FEAT_NV_IMPLEMENTED | .FEAT_LRCPC_IMPLEMENTED | .FEAT_JSCVT_IMPLEMENTED | .FEAT_FPACCOMBINE_IMPLEMENTED | .FEAT_FPAC_IMPLEMENTED | .FEAT_FCMA_IMPLEMENTED | .FEAT_EPAC_IMPLEMENTED | .FEAT_CONSTPACFIELD_IMPLEMENTED | .FEAT_CCIDX_IMPLEMENTED | .FEAT_XNX_IMPLEMENTED | .FEAT_VPIPT_IMPLEMENTED | .FEAT_UAO_IMPLEMENTED | .FEAT_TTCNP_IMPLEMENTED | .FEAT_SVE_IMPLEMENTED | .FEAT_SPE_IMPLEMENTED | .FEAT_SM4_IMPLEMENTED | .FEAT_SM3_IMPLEMENTED | .FEAT_SHA512_IMPLEMENTED | .FEAT_SHA3_IMPLEMENTED | .FEAT_RAS_IMPLEMENTED | .FEAT_PCSRv8p2_IMPLEMENTED | .FEAT_PAN2_IMPLEMENTED | .FEAT_MPAM_IMPLEMENTED | .FEAT_LVA_IMPLEMENTED | .FEAT_LSMAOC_IMPLEMENTED | .FEAT_LPA_IMPLEMENTED | .FEAT_IESB_IMPLEMENTED | .FEAT_I8MM_IMPLEMENTED | .FEAT_HPDS2_IMPLEMENTED | .FEAT_FP16_IMPLEMENTED | .FEAT_F64MM_IMPLEMENTED | .FEAT_F32MM_IMPLEMENTED | .FEAT_EDHSR_IMPLEMENTED | .FEAT_Debugv8p2_IMPLEMENTED | .FEAT_DPB_IMPLEMENTED | .FEAT_ASMv8p2_IMPLEMENTED | .FEAT_AA32I8MM_IMPLEMENTED | .FEAT_AA32HPD_IMPLEMENTED | .FEAT_AA32BF16_IMPLEMENTED | .FEAT_VMID16_IMPLEMENTED | .FEAT_VHE_IMPLEMENTED | .FEAT_RDM_IMPLEMENTED | .FEAT_PMUv3p1_IMPLEMENTED | .FEAT_PAN_IMPLEMENTED | .FEAT_LSE_IMPLEMENTED | .FEAT_LOR_IMPLEMENTED | .FEAT_HPDS_IMPLEMENTED | .FEAT_HAFDBS_IMPLEMENTED | .FEAT_Debugv8p1_IMPLEMENTED | .FEAT_CRC32_IMPLEMENTED | .FEAT_nTLBPA_IMPLEMENTED | .FEAT_TRC_SR_IMPLEMENTED | .FEAT_TRC_EXT_IMPLEMENTED | .FEAT_SHA256_IMPLEMENTED | .FEAT_SHA1_IMPLEMENTED | .FEAT_PMUv3_EXT32_IMPLEMENTED | .FEAT_PMUv3_EXT_IMPLEMENTED | .FEAT_PMUv3_IMPLEMENTED | .FEAT_PMULL_IMPLEMENTED | .FEAT_PCSRv8_IMPLEMENTED | .FEAT_IVIPT_IMPLEMENTED | .FEAT_GICv4p1_IMPLEMENTED | .FEAT_GICv4_IMPLEMENTED | .FEAT_GICv3p1_IMPLEMENTED | .FEAT_GICv3_TDIR_IMPLEMENTED | .FEAT_GICv3_LEGACY_IMPLEMENTED | .FEAT_GICv3_IMPLEMENTED | .FEAT_FP_IMPLEMENTED | .FEAT_ETS2_IMPLEMENTED | .FEAT_ETMv4p6_IMPLEMENTED | .FEAT_ETMv4p5_IMPLEMENTED | .FEAT_ETMv4p4_IMPLEMENTED | .FEAT_ETMv4p3_IMPLEMENTED | .FEAT_ETMv4p2_IMPLEMENTED | .FEAT_ETMv4p1_IMPLEMENTED | .FEAT_ETMv4_IMPLEMENTED | .FEAT_DoubleLock_IMPLEMENTED | .FEAT_CSV2_3_IMPLEMENTED | .FEAT_CSV2_2_IMPLEMENTED | .FEAT_CSV2_1p2_IMPLEMENTED | .FEAT_CSV2_1p1_IMPLEMENTED | .FEAT_AdvSIMD_IMPLEMENTED | .FEAT_AES_IMPLEMENTED | .FEAT_EL3_IMPLEMENTED | .FEAT_EL2_IMPLEMENTED | .FEAT_EL1_IMPLEMENTED | .FEAT_EL0_IMPLEMENTED | .FEAT_AA64EL3_IMPLEMENTED | .FEAT_AA64EL2_IMPLEMENTED | .FEAT_AA64EL1_IMPLEMENTED | .FEAT_AA64EL0_IMPLEMENTED | .FEAT_AA32EL3_IMPLEMENTED | .FEAT_AA32EL2_IMPLEMENTED | .FEAT_AA32EL1_IMPLEMENTED | .FEAT_AA32EL0_IMPLEMENTED => true
  | _ => false

def inOriginBankSignal : Bank_Signal → Bool
  | .DBGEN | .SPIDEN | .RLPIDEN | .RTPIDEN => true
  | _ => false

/-- Finite EL0-frozen control register agreement between initial state `r1` and intermediate
EL0 state `r2`. Preserved by every user-accessible register write. -/
structure OriginRegsEq (r1 r2 : Regs) : Prop where
  el : r1.PSTATE.EL = r2.PSTATE.EL
  nrw : r1.PSTATE.nRW = r2.PSTATE.nRW
  feat : r1.FeatureImpl = r2.FeatureImpl
  variant : r1.VariantImplemented = r2.VariantImplemented
  b64 : ∀ reg, inOriginBank64 reg = true → r1.bank_BitVec_64 reg = r2.bank_BitVec_64 reg
  b128 : ∀ reg, inOriginBank128 reg = true → r1.bank_BitVec_128 reg = r2.bank_BitVec_128 reg
  b32 : ∀ reg, inOriginBank32 reg = true → r1.bank_BitVec_32 reg = r2.bank_BitVec_32 reg
  b2 : ∀ reg, inOriginBank2 reg = true → r1.bank_BitVec_2 reg = r2.bank_BitVec_2 reg
  bInt : ∀ reg, inOriginBankInt reg = true → r1.bank_Int reg = r2.bank_Int reg
  bBool : ∀ reg, inOriginBankBool reg = true → r1.bank_Bool reg = r2.bank_Bool reg
  bSignal : ∀ reg, inOriginBankSignal reg = true → r1.bank_Signal reg = r2.bank_Signal reg
  edscr_hde : _get_EDSCR_Type_HDE (Register._EDSCR.get r1) = _get_EDSCR_Type_HDE (Register._EDSCR.get r2)

theorem originRegsEq_refl (r : Regs) : OriginRegsEq r r where
  el := rfl; nrw := rfl; feat := rfl; variant := rfl
  b64 _ _ := rfl; b128 _ _ := rfl; b32 _ _ := rfl; b2 _ _ := rfl
  bInt _ _ := rfl; bBool _ _ := rfl; bSignal _ _ := rfl; edscr_hde := rfl

theorem originRegsEq_of_regs {r0 r1 r2 : Regs} (h : r2 = r1) (ho : OriginRegsEq r0 r1) :
    OriginRegsEq r0 r2 := h ▸ ho

/-! ## Minimal explicit control profile `OriginControls` -/

/-- Minimal explicit EL0 control profile required for generic `machineTop` event-origin
attribution (`ClsTouchesEl0 ∧ TTWWritesInWalk`). -/
structure OriginControls (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  a64 : s.regs.PSTATE.nRW = 0#1
  idle : Register.SPESampleInFlight.get s.regs = false
  speOff : _get_PMBLIMITR_EL1_Type_E (Register.PMBLIMITR_EL1.get s.regs) = 0#1
  cfgAll : ∀ va : BitVec 64, ∃ c, cfgAt s va = some c
  cfgSame : ∀ u, OriginRegsEq s.regs u.regs → ∀ va, cfgAt u va = cfgAt s va
  cfgUniform : ∀ va1 va2 c1 c2, cfgAt s va1 = some c1 → cfgAt s va2 = some c2 →
    c1.ee = c2.ee ∧ c1.ha = c2.ha ∧ c1.hd = c2.hd
  cfgBounds : ∀ va c, cfgAt s va = some c → 12 ≤ c.iaBits ∧ 12 ≤ c.oaBits
  cfgPage : ∀ va i, va.toNat % 4096 + i < 4096 → cfgAt s (BitVec.ofNat 64 (va.toNat + i)) = cfgAt s va
  inScope : ∀ (u : State) (m : Mem) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg),
    OriginRegsEq s.regs u.regs → TakenMem s m → cfgAt s va = some c →
    acc.el = EL0 → acc.ss = SecurityState.SS_NonSecure →
    OriginTranslateKind acc.acctype →
    (acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) →
    OriginInScope {u with mem := m} va acc c
  noGICData : ∀ a, IsEl0ReadByte s a → a >>> 16 ≠ GIC_BASE.toNat
  secStateEL0 : ∀ u, OriginRegsEq s.regs u.regs → ∀ a t, SecurityStateAtEL EL0 u = .ok a t → a = .SS_NonSecure
  noRme : featureAt s.regs .FEAT_RME = false
  noLS64 : featureAt s.regs .FEAT_LS64 = false
  noTHE : featureAt s.regs .FEAT_THE = false
  noTME : featureAt s.regs .FEAT_TME = false
  noMTE2 : featureAt s.regs .FEAT_MTE2 = false
  noSME : featureAt s.regs .FEAT_SME = false
  noSME2 : featureAt s.regs .FEAT_SME2 = false
  noGCS : featureAt s.regs .FEAT_GCS = false
  noMOPS : featureAt s.regs .FEAT_MOPS = false
  noLS64_V : featureAt s.regs .FEAT_LS64_V = false
  noLS64_ACCDATA : featureAt s.regs .FEAT_LS64_ACCDATA = false
  gcsEl0Off : featureAt s.regs .FEAT_AA64EL3 = true ∧
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1

/-! ## State predicates `OEL0`, `OTT`, `OFF` and core `Orig` property -/

abbrev OPred := State → Mem → State → Prop

/-- Active EL0 state with frozen control registers and shadow trace memory satisfying `TakenMem`. -/
def OEL0 : OPred := fun s m_ref u =>
  OriginControls s ∧ ReadDescDisj s ∧ OriginRegsEq s.regs u.regs ∧ TakenMem s m_ref

/-- Any post-exception state with no SPE sample in flight. -/
def OTT : OPred := fun _ _ u => Register.SPESampleInFlight.get u.regs = false

/-- Unreachable state (postcondition of non-returning exception entry). -/
def OFF : OPred := fun _ _ _ => False

theorem oel0_el {s u : State} {m_ref : Mem} (h : OEL0 s m_ref u) : u.regs.PSTATE.EL = 0#2 :=
  h.2.2.1.el.symm.trans h.1.el0

theorem oel0_nrw {s u : State} {m_ref : Mem} (h : OEL0 s m_ref u) : u.regs.PSTATE.nRW = 0#1 :=
  h.2.2.1.nrw.symm.trans h.1.a64

theorem oel0_idle {s u : State} {m_ref : Mem} (h : OEL0 s m_ref u) :
    Register.SPESampleInFlight.get u.regs = false := by
  have hb := h.2.2.1.bBool .SPESampleInFlight rfl
  exact hb.symm.trans h.1.idle

theorem oel0_speOff {s u : State} {m_ref : Mem} (h : OEL0 s m_ref u) :
    _get_PMBLIMITR_EL1_Type_E (Register.PMBLIMITR_EL1.get u.regs) = 0#1 := by
  have hb := h.2.2.1.b64 .PMBLIMITR_EL1 rfl
  show _get_PMBLIMITR_EL1_Type_E (u.regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1
  rw [← hb]
  exact h.1.speOff

theorem ott_of_oel0 {s u : State} {m_ref : Mem} (h : OEL0 s m_ref u) : OTT s m_ref u :=
  oel0_idle h

/-- Append helpers for `ClsTouchesEl0` and `TTWWritesInWalk`. -/
theorem clsTouchesEl0_nil (s : State) : ClsTouchesEl0 s [] := fun _ h => nomatch h
theorem ttwWritesInWalk_nil (s : State) : TTWWritesInWalk s [] := fun _ h => nomatch h

theorem clsTouchesEl0_append {s : State} {d1 d2 : List Sail.ConcurrencyInterfaceV1.Event}
    (h1 : ClsTouchesEl0 s d1) (h2 : ClsTouchesEl0 s d2) : ClsTouchesEl0 s (d1 ++ d2) := by
  intro x hx a ht
  rcases List.mem_append.mp hx with h | h
  · exact h1 x h a ht
  · exact h2 x h a ht

theorem ttwWritesInWalk_append {s : State} {d1 d2 : List Sail.ConcurrencyInterfaceV1.Event}
    (h1 : TTWWritesInWalk s d1) (h2 : TTWWritesInWalk s d2) : TTWWritesInWalk s (d1 ++ d2) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

/-- Core event-origin property over `M α`. -/
def Orig (A B : OPred) {α : Type} (p : M α) : Prop :=
  MemReify p ∧
  ∀ (s : State) (m_ref : Mem) (u : State),
    A s m_ref u →
    Side armCls u.mem m_ref (newEvents u (p u)) →
    (ClsTouchesEl0 s (newEvents u (p u)) ∧ TTWWritesInWalk s (newEvents u (p u))) ∧
    (∀ a t, p u = .ok a t → B s (replayWrites (newEvents u (p u)) m_ref) t) ∧
    (Register.SPESampleInFlight.get u.regs = false →
      Register.SPESampleInFlight.get (finSt (p u)).regs = false)

/-! ## Structural & monadic closure rules for `Orig` -/

def OImp (A B : OPred) : Prop := ∀ s m u, A s m u → B s m u
theorem oimp_refl (A : OPred) : OImp A A := fun _ _ _ h => h
theorem oimp_ET : OImp OEL0 OTT := fun _ _ _ h => ott_of_oel0 h
theorem oimp_F (B : OPred) : OImp OFF B := fun _ _ _ h => h.elim

/-- A step that keeps `u.regs` and `m_ref` (no writes) preserves `A` into `B`. -/
def ORS (A B : OPred) : Prop := ∀ s m u t, A s m u → t.regs = u.regs → B s m t
theorem ors_EE : ORS OEL0 OEL0 := fun _ _ _ _ h hr =>
  ⟨h.1, h.2.1, originRegsEq_of_regs hr h.2.2.1, h.2.2.2⟩
theorem ors_ET : ORS OEL0 OTT := fun _ _ _ _ h hr => by
  unfold OTT; rw [hr]; exact oel0_idle h
theorem ors_TT : ORS OTT OTT := fun _ _ _ _ h hr => by
  unfold OTT at h ⊢; rw [hr]; exact h
theorem ors_F (B : OPred) : ORS OFF B := fun _ _ _ _ h _ => h.elim

theorem orig_weaken {A A' B B' : OPred} {α : Type} (p : M α) (hp : Orig A' B' p)
    (ha : OImp A A') (hb : OImp B' B) : Orig A B p :=
  ⟨hp.1, fun s m u hu hs =>
    let ⟨hlog, hok, hid⟩ := hp.2 s m u (ha s m u hu) hs
    ⟨hlog, fun a t ht => hb _ _ _ (hok a t ht), hid⟩⟩

theorem orig_of_same {A B : OPred} {α : Type} (p : M α)
    (same : ∀ u : St, (finSt (p u)).events = u.events ∧ (finSt (p u)).mem = u.mem ∧
      (finSt (p u)).regs = u.regs) (hr : ORS A B) : Orig A B p := by
  refine ⟨MemReify.of_same p (fun u => ⟨(same u).1, (same u).2.1⟩), fun s m u hu _ => ?_⟩
  have hnev : newEvents u (p u) = [] := newEvents_of (d := []) (by rw [(same u).1, List.append_nil])
  rw [hnev]
  refine ⟨⟨clsTouchesEl0_nil s, ttwWritesInWalk_nil s⟩, ?_, fun hid => by rw [(same u).2.2]; exact hid⟩
  intro a t ht
  have hreg : t.regs = u.regs := by have := (same u).2.2; rw [ht] at this; exact this
  exact hr s m u t hu hreg

theorem orig_pure {A B : OPred} {α : Type} (a : α) (hr : ORS A B) : Orig A B (pure a : M α) :=
  orig_of_same _ (fun _ => ⟨rfl, rfl, rfl⟩) hr

theorem orig_throw {A B : OPred} {α : Type} (e : Sail.Error ArmFull.exception) :
    Orig A B (EStateM.throw e : M α) := by
  refine ⟨mr_throw e, fun s m u _ _ => ?_⟩
  have hnev : newEvents u ((EStateM.throw e : M α) u) = [] :=
    newEvents_of (d := []) (by simp [EStateM.throw, finSt])
  rw [hnev]
  exact ⟨⟨clsTouchesEl0_nil s, ttwWritesInWalk_nil s⟩, (fun _ _ h => by cases h), fun h => h⟩

theorem orig_readReg {A B : OPred} {α : Type} (r : RegisterRef ArmFull.Regs α) (hr : ORS A B) :
    Orig A B (readReg r : M α) :=
  orig_of_same _ (fun _ => ⟨rfl, rfl, rfl⟩) hr

theorem orig_occ {A B : OPred} (n : Nat) (hr : ORS A B) : Orig A B (occLabel n : M ChoiceLabel) :=
  orig_of_same _ (fun _ => ⟨rfl, rfl, rfl⟩) hr

theorem orig_chooseAt {A B : OPred} (q : Sail.Primitive) (l : ChoiceLabel) (hr : ORS A B) :
    Orig A B (PreSail.chooseAt q l : M q.reflect) :=
  orig_of_same _ (fun _ => ⟨rfl, rfl, rfl⟩) hr

theorem orig_choose {A B : OPred} (q : Sail.Primitive) (hr : ORS A B) :
    Orig A B (PreSail.choose q : M q.reflect) :=
  orig_of_same _ (fun _ => ⟨rfl, rfl, rfl⟩) hr

theorem orig_writeReg {A B : OPred} {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (hw : ∀ s m u, A s m u → B s m {u with regs := r.set v u.regs})
    (hid : ∀ u : St, Register.SPESampleInFlight.get u.regs = false →
      Register.SPESampleInFlight.get (r.set v u.regs) = false) :
    Orig A B (writeReg r v : M PUnit) := by
  refine ⟨mr_writeReg r v, fun s m u hu _ => ?_⟩
  have hnev : newEvents u ((writeReg r v : M PUnit) u) = [] :=
    newEvents_of (d := []) (by simp [writeReg, PreSail.writeReg, modify, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, finSt])
  rw [hnev]
  refine ⟨⟨clsTouchesEl0_nil s, ttwWritesInWalk_nil s⟩, ?_, fun h => hid u h⟩
  intro a t ht
  simp only [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, EStateM.Result.ok.injEq] at ht
  rcases ht with ⟨_, rfl⟩
  exact hw s m u hu

theorem orig_bind {A C : OPred} (B : OPred) {α β : Type} (p : M α) (f : α → M β)
    (hp : Orig A B p) (hf : ∀ a, Orig B C (f a)) : Orig A C (p >>= f) := by
  refine ⟨mr_bind p f hp.1 (fun a => (hf a).1), fun s m u hu hside => ?_⟩
  obtain ⟨dp, hep, hmp⟩ := hp.1 u
  have hnp : newEvents u (p u) = dp := newEvents_of hep
  cases hpu : p u with
  | error e t =>
    rw [bind_err hpu] at hside ⊢
    have h1 := hp.2 s m u hu (by rw [hpu]; exact hside)
    rw [hpu] at h1
    exact ⟨h1.1, (fun _ _ h => by cases h), h1.2.2⟩
  | ok a t =>
    rw [bind_ok hpu] at hside ⊢
    rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
    obtain ⟨df, hef, hmf⟩ := (hf a).1 t
    have htot : (finSt (f a t)).events.toList = u.events.toList ++ (dp ++ df) := by
      rw [hef, hep, List.append_assoc]
    have hntot : newEvents u (f a t) = dp ++ df := newEvents_of htot
    have hnf : newEvents t (f a t) = df := newEvents_of hef
    rw [hntot, side_append] at hside
    have h1 := hp.2 s m u hu (by rw [hnp]; exact hside.1)
    have hB : B s (replayWrites dp m) t := by rw [← hnp]; exact h1.2.1 a t hpu
    have hside_f : Side armCls t.mem (replayWrites dp m) (newEvents t (f a t)) := by
      rw [hnf, hmp]; exact hside.2
    have h2 := (hf a).2 s (replayWrites dp m) t hB hside_f
    refine ⟨⟨?_, ?_⟩, ?_, fun hid => h2.2.2 (by have := h1.2.2 hid; rw [hpu] at this; exact this)⟩
    · rw [hntot]; exact clsTouchesEl0_append (by rw [← hnp]; exact h1.1.1) (by rw [← hnf]; exact h2.1.1)
    · rw [hntot]; exact ttwWritesInWalk_append (by rw [← hnp]; exact h1.1.2) (by rw [← hnf]; exact h2.1.2)
    · intro b v hv
      rw [hntot, replayWrites_append]
      rw [← hnf]
      exact h2.2.1 b v hv

theorem orig_tryCatch {A B : OPred} {α : Type} (hA : OImp A OTT) (p : M α)
    (h : Sail.Error ArmFull.exception → M α) (hp : Orig A B p) (hh : ∀ e, Orig OTT B (h e)) :
    Orig A B (EStateM.tryCatch p h) := by
  refine ⟨mr_tryCatch p h hp.1 (fun e => (hh e).1), fun s m u hu hside => ?_⟩
  obtain ⟨dp, hep, hmp⟩ := hp.1 u
  have hnp : newEvents u (p u) = dp := newEvents_of hep
  cases hpu : p u with
  | ok a t =>
    have htc : EStateM.tryCatch p h u = .ok a t := by simp only [EStateM.tryCatch, hpu]
    rw [htc] at hside ⊢
    have h1 := hp.2 s m u hu (by rw [hpu]; exact hside)
    rw [hpu] at h1
    exact h1
  | error e t =>
    have htc : EStateM.tryCatch p h u = h e t := by simp only [EStateM.tryCatch, hpu]; rfl
    rw [htc] at hside ⊢
    rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
    obtain ⟨dh, heh, _⟩ := (hh e).1 t
    have htot : (finSt (h e t)).events.toList = u.events.toList ++ (dp ++ dh) := by
      rw [heh, hep, List.append_assoc]
    have hntot : newEvents u (h e t) = dp ++ dh := newEvents_of htot
    have hnh : newEvents t (h e t) = dh := newEvents_of heh
    rw [hntot, side_append] at hside
    have h1 := hp.2 s m u hu (by rw [hnp]; exact hside.1)
    have ht_idle : OTT s (replayWrites dp m) t := by
      have := h1.2.2 (hA s m u hu)
      rw [hpu] at this; exact this
    have hside_h : Side armCls t.mem (replayWrites dp m) (newEvents t (h e t)) := by
      rw [hnh, hmp]; exact hside.2
    have h2 := (hh e).2 s (replayWrites dp m) t ht_idle hside_h
    refine ⟨⟨?_, ?_⟩, ?_, fun hid => h2.2.2 (by have := h1.2.2 hid; rw [hpu] at this; exact this)⟩
    · rw [hntot]; exact clsTouchesEl0_append (by rw [← hnp]; exact h1.1.1) (by rw [← hnh]; exact h2.1.1)
    · rw [hntot]; exact ttwWritesInWalk_append (by rw [← hnp]; exact h1.1.2) (by rw [← hnh]; exact h2.1.2)
    · intro b v hv
      rw [hntot, replayWrites_append]
      rw [← hnh]
      exact h2.2.1 b v hv

/-- Final `HwISA` projection: `Orig OEL0 OTT p` yields `ClsTouchesEl0 s x.log ∧ TTWWritesInWalk s x.log`
directly from `HwISA p x s0 m'` with `s = {pre with mem := x.mem}` and `OriginRegsEq pre.regs s0.regs`. -/
theorem hwISA_origins_of_orig {α : Type} {p : M α} (hp : Orig OEL0 OTT p)
    {x : HwTrace} {pre s0 : State} {m' : Mem}
    (h : HwISA p x s0 m')
    (hregs : OriginRegsEq pre.regs s0.regs)
    (hctrl : OriginControls {pre with mem := x.mem})
    (hdis : ReadDescDisj {pre with mem := x.mem}) :
    ClsTouchesEl0 {pre with mem := x.mem} x.log ∧ TTWWritesInWalk {pre with mem := x.mem} x.log := by
  let s : State := {pre with mem := x.mem}
  let u : State := {s0 with mem := m'}
  have hA : OEL0 s s.mem u := ⟨hctrl, hdis, hregs, takenMem_refl s⟩
  have hside : Side armCls u.mem s.mem (newEvents u (p u)) := by
    have hlog : newEvents u (p u) = x.log := h.1
    rw [hlog]
    exact h.2.2
  have ⟨hres, _, _⟩ := hp.2 s s.mem u hA hside
  have hlog : newEvents u (p u) = x.log := h.1
  rwa [hlog] at hres

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
