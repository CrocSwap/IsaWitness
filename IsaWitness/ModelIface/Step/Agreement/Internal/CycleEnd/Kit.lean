/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.SpeQueryAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.RegisterAgreement
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
/-!
# `ModelIface.Step.Agreement.Internal.CycleEnd.Kit`: `__CycleEnd` agreement kit (D2278(3), piece 1)

The claim (`Statement`): every effect of `__CycleEnd ()` is a function of the input set `cycReads`,
for every start state with `EDECR.PME = 0` (`PmeOff`, part of `Debug.Off`). Two runs from states
that agree on `cycReads` and on any larger register set `V`, with equal non-register state, end
with the same outcome, agreement on `V` and equal non-register state (`GuardedRequires`).

`cycReads` lists, by class, the timing counters (`timingReads`, named), trace-determined PMU, SPE
and interrupt state (`traceReads`), implementation constants (`featureReads`), configuration and
enable registers (`configReads`), and `PSTATE.EL` and `PSTATE.nRW` (`pstateReads`). It holds no
general-purpose, SIMD/SVE or `FFR` register, no `_PC` and not `NZCV` (`cycReads_disj_*`, by
`decide`). `PSTATE` is read whole by the model; `pstate_bind` accepts such a read only when the
continuation depends on `EL` and `nRW` alone (`k p = k (elNrw p)`, checked by `rfl` at each read).

The guard is needed: with `EDECR.PME = 1` the PMU-overflow halt (`Halt DebugHalt_EDBGRQ`, in
`CheckForPMUOverflow`) enters Debug state, which reads and writes the SIMD/SVE registers and `_PC`.
-/

noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.UserView.RegisterAgreement
open Regime SimdAccess

namespace IsaWitness.Std.Debug.CycleEnd
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
@[expose] public section

/-- Timing counters, named: the cycle counter (`PMCCNTR_EL0`, `_PMCCNTR`), the cycle count and the
system counter (`PhysicalCount`). They are inputs, because the cycle-counter overflow and the timer
conditions read them, and never observables (`timingLocs`). -/
def timingReads : List Loc := [
  .bBitVec_64 .PMCCNTR_EL0, .bBitVec_64 ._PMCCNTR, .bInt .__cycle_count, .field .PhysicalCount]

/-- Trace-determined PMU, SPE, BRBE and interrupt state: event counters, overflow flags, the event
accumulator, the SPE sample counter, `_EDSCR`, `BRBFCR_EL1` and `__GIC_Active`. -/
def traceReads : List Loc := [
  .bBitVec_32 ._EDSCR, .bBitVec_32 ._PMOVSR, .bBitVec_32 ._PMOVSSET, .bBitVec_64 .BRBFCR_EL1,
  .bBitVec_64 .MDCCSR_EL0, .bBitVec_64 .PMICNTR_EL0, .bBitVec_64 .PMOVSCLR_EL0,
  .bBitVec_64 .PMOVSSET_EL0, .bBitVec_64 .SPESampleEvents, .bBool .SPESampleInFlight,
  .bOption_InterruptID .__GIC_Active, .bVector_BitVec_32_31 ._PMEVCNTR,
  .bVector_BitVec_64_32 .PMEVCNTR_EL0, .bVector_Bool_32 .SPESampleCounterPending,
  .field .PMUEventAccumulator, .field .PMULastThresholdValue, .field .SPESampleCounter]

/-- Implementation constants: feature flags, IMPDEF choices and ID registers. -/
def featureReads : List Loc := [
  .bBitVec_16 .__mpam_partid_max, .bBitVec_2 .__impdef_TG0, .bBitVec_2 .__impdef_TG1,
  .bBitVec_4 .__mpam_frac, .bBitVec_4 .__mpam_major, .bBitVec_4 .__mte_implemented,
  .bBitVec_64 .CFG_RVBAR, .bBitVec_64 .CTR_EL0, .bBitVec_8 .__mpam_pmg_max,
  .bBool .C40_IMPDEF_BOOL_0, .bBool .C40_IMPDEF_BOOL_1, .bBool .C40_IMPDEF_BOOL_11,
  .bBool .C40_IMPDEF_BOOL_2, .bBool .C40_IMPDEF_BOOL_3, .bBool .C40_IMPDEF_BOOL_4,
  .bBool .C40_IMPDEF_BOOL_5, .bBool .C40_IMPDEF_BOOL_6, .bBool .C40_IMPDEF_BOOL_9,
  .bBool .C47_IMPDEF_TRANSACTIONAL_SYSREG_ACCESS, .bBool .FEAT_AA32HPD_IMPLEMENTED,
  .bBool .FEAT_AES_IMPLEMENTED, .bBool .FEAT_BRBE_IMPLEMENTED, .bBool .FEAT_BRBEv1p1_IMPLEMENTED,
  .bBool .FEAT_CLRBHB_IMPLEMENTED, .bBool .FEAT_CNTSC_IMPLEMENTED,
  .bBool .FEAT_CONSTPACFIELD_IMPLEMENTED, .bBool .FEAT_D128_IMPLEMENTED,
  .bBool .FEAT_EPAC_IMPLEMENTED, .bBool .FEAT_FP16_IMPLEMENTED, .bBool .FEAT_LPA2_IMPLEMENTED,
  .bBool .FEAT_LS64_ACCDATA_IMPLEMENTED, .bBool .FEAT_LS64_IMPLEMENTED,
  .bBool .FEAT_LS64_V_IMPLEMENTED, .bBool .FEAT_LSE128_IMPLEMENTED, .bBool .FEAT_LVA3_IMPLEMENTED,
  .bBool .FEAT_MPAM_IMPLEMENTED, .bBool .FEAT_MTE3_IMPLEMENTED, .bBool .FEAT_MTE4_IMPLEMENTED,
  .bBool .FEAT_MTE_CANONICAL_TAGS_IMPLEMENTED, .bBool .FEAT_MTE_PERM_IMPLEMENTED,
  .bBool .FEAT_MTE_STORE_ONLY_IMPLEMENTED, .bBool .FEAT_NV2_IMPLEMENTED,
  .bBool .FEAT_NV_IMPLEMENTED, .bBool .FEAT_PACIMP_IMPLEMENTED,
  .bBool .FEAT_PACQARMA3_IMPLEMENTED, .bBool .FEAT_PACQARMA5_IMPLEMENTED,
  .bBool .FEAT_PAN3_IMPLEMENTED, .bBool .FEAT_PMULL_IMPLEMENTED,
  .bBool .FEAT_PMUv3_TH_IMPLEMENTED, .bBool .FEAT_RME_IMPLEMENTED, .bBool .FEAT_RNG_IMPLEMENTED,
  .bBool .FEAT_S1PIE_IMPLEMENTED, .bBool .FEAT_S1POE_IMPLEMENTED, .bBool .FEAT_S2PIE_IMPLEMENTED,
  .bBool .FEAT_S2POE_IMPLEMENTED, .bBool .FEAT_SCTLR2_IMPLEMENTED, .bBool .FEAT_SHA1_IMPLEMENTED,
  .bBool .FEAT_SHA256_IMPLEMENTED, .bBool .FEAT_SHA3_IMPLEMENTED, .bBool .FEAT_SHA512_IMPLEMENTED,
  .bBool .FEAT_SM3_IMPLEMENTED, .bBool .FEAT_SM4_IMPLEMENTED, .bBool .FEAT_SME_FA64_IMPLEMENTED,
  .bBool .FEAT_SME_IMPLEMENTED, .bBool .FEAT_SYSINSTR128_IMPLEMENTED,
  .bBool .FEAT_SYSREG128_IMPLEMENTED, .bBool .FEAT_TCR2_IMPLEMENTED, .bBool .FEAT_THE_IMPLEMENTED,
  .bBool .FEAT_VMID16_IMPLEMENTED, .bBool .FEAT_WFxT_IMPLEMENTED,
  .bBool .__apply_effective_shareability, .bBool .__cpy_mops_option_a_supported,
  .bBool .__cpyf_mops_option_a_supported, .bBool .__empam_force_ns_RAO,
  .bBool .__empam_force_ns_implemented, .bBool .__empam_sdeflt_implemented,
  .bBool .__empam_tidr_implemented, .bBool .__feat_rpres, .bBool .__has_sme_priority_control,
  .bBool .__highest_el_aarch32, .bBool .__isb_is_branch, .bBool .__mpam_has_hcr,
  .bBool .__set_mops_option_a_supported, .bBool .__setg_mops_option_a_supported,
  .bBool .__sme_only, .bBool .v8Ap0_IMPLEMENTED, .bBool .v8Ap1_IMPLEMENTED,
  .bBool .v8Ap2_IMPLEMENTED, .bBool .v8Ap3_IMPLEMENTED, .bBool .v8Ap4_IMPLEMENTED,
  .bBool .v8Ap5_IMPLEMENTED, .bBool .v8Ap6_IMPLEMENTED, .bBool .v8Ap7_IMPLEMENTED,
  .bBool .v8Ap8_IMPLEMENTED, .bBool .v8Ap9_IMPLEMENTED, .bBool .v9Ap0_IMPLEMENTED,
  .bBool .v9Ap1_IMPLEMENTED, .bBool .v9Ap2_IMPLEMENTED, .bBool .v9Ap3_IMPLEMENTED,
  .bBool .v9Ap4_IMPLEMENTED, .bInt .NUM_BRBE_RECORDS, .bInt .NUM_BREAKPOINTS,
  .bInt .NUM_PMU_COUNTERS, .bInt .NUM_WATCHPOINTS, .bInt .__block_bbm_implemented,
  .bInt .__clock_divider, .bInt .__has_sve_extended_bf16, .bInt .__max_implemented_smeveclen,
  .bInt .__max_implemented_sveveclen, .bInt .__supported_pa_size, .field .FeatureImpl,
  .field .__mpam_vpmr_max]

/-- Configuration and enable registers: PMU, SPE, BRBE, debug and timer controls (with the timer
compare values), security and hypervisor controls, and the authentication signals. -/
def configReads : List Loc := [
  .bBitVec_32 .CNTCR, .bBitVec_32 .CNTP_CTL_S, .bBitVec_32 .CNTSCR, .bBitVec_32 .EDECR,
  .bBitVec_32 .SCR, .bBitVec_32 .SDCR, .bBitVec_32 ._CNTHP_CTL, .bBitVec_32 ._CNTP_CTL_NS,
  .bBitVec_32 ._DBGOSDLR, .bBitVec_32 ._DBGPRCR, .bBitVec_32 ._HDCR, .bBitVec_32 ._PMCCFILTR,
  .bBitVec_32 ._PMCNTENCLR, .bBitVec_32 ._PMCNTENSET, .bBitVec_32 ._PMCR,
  .bBitVec_32 ._PMINTENCLR, .bBitVec_32 ._SDER, .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2,
  .bBitVec_64 .CNTHCTL_EL2, .bBitVec_64 .CNTHPS_CTL_EL2, .bBitVec_64 .CNTHPS_CVAL_EL2,
  .bBitVec_64 .CNTHP_CTL_EL2, .bBitVec_64 .CNTHP_CVAL_EL2, .bBitVec_64 .CNTHVS_CTL_EL2,
  .bBitVec_64 .CNTHVS_CVAL_EL2, .bBitVec_64 .CNTHV_CTL_EL2, .bBitVec_64 .CNTHV_CVAL_EL2,
  .bBitVec_64 .CNTKCTL_EL1, .bBitVec_64 .CNTPOFF_EL2, .bBitVec_64 .CNTPS_CTL_EL1,
  .bBitVec_64 .CNTPS_CVAL_EL1, .bBitVec_64 .CNTP_CTL_EL0, .bBitVec_64 .CNTP_CVAL_EL0,
  .bBitVec_64 .CNTP_CVAL_S, .bBitVec_64 .CNTVOFF_EL2, .bBitVec_64 .CNTV_CTL_EL0,
  .bBitVec_64 .CNTV_CVAL_EL0, .bBitVec_64 .DBGPRCR_EL1, .bBitVec_64 .HCR_EL2,
  .bBitVec_64 .MDCR_EL2, .bBitVec_64 .MDCR_EL3, .bBitVec_64 .OSDLR_EL1, .bBitVec_64 .PMBSR_EL1,
  .bBitVec_64 .PMCCFILTR_EL0, .bBitVec_64 .PMCNTENCLR_EL0, .bBitVec_64 .PMCNTENSET_EL0,
  .bBitVec_64 .PMCR_EL0, .bBitVec_64 .PMICFILTR_EL0, .bBitVec_64 .PMINTENCLR_EL1,
  .bBitVec_64 .SCR_EL3, .bBitVec_64 .SDER32_EL2, .bBitVec_64 ._CNTHP_CVAL,
  .bBitVec_64 ._CNTP_CVAL_NS, .bBitVec_64 ._SDER32_EL3, .bInt .__num_ctx_breakpoints,
  .bSignal .DBGEN, .bSignal .NIDEN, .bSignal .RLPIDEN, .bSignal .RTPIDEN, .bSignal .SPIDEN,
  .bSignal .SPNIDEN, .bVector_BitVec_32_31 ._PMEVTYPER, .bVector_BitVec_64_32 .PMEVTYPER_EL0]

/-- The `PSTATE` fields `__CycleEnd` reads. -/
def pstateReads : List Loc := [.pstate .EL, .pstate .nRW]

/-- The input set of `__CycleEnd ()` under `PmeOff`. -/
def cycReads : List Loc := timingReads ++ traceReads ++ featureReads ++ configReads ++ pstateReads

/-- The timing locations, excluded from the observables by name: the counters of `timingReads`, the
cycle bookkeeping (`__clock_divider`), the branch-record timestamp `BRBTS_EL1` (written from the
system counter) and the timer control registers, whose `ISTATUS` bits the system counter sets. -/
def timingLocs : List Loc :=
  timingReads ++ [.bInt .__clock_divider, .bBitVec_64 .BRBTS_EL1, .bBitVec_64 .CNTP_CTL_EL0,
    .bBitVec_32 ._CNTP_CTL_NS, .bBitVec_32 .CNTP_CTL_S, .bBitVec_64 .CNTHP_CTL_EL2,
    .bBitVec_32 ._CNTHP_CTL, .bBitVec_64 .CNTV_CTL_EL0, .bBitVec_64 .CNTHPS_CTL_EL2,
    .bBitVec_64 .CNTPS_CTL_EL1, .bBitVec_64 .CNTHV_CTL_EL2, .bBitVec_64 .CNTHVS_CTL_EL2]

/-- `cycReads` holds no general-purpose register. -/
theorem cycReads_disj_gpr :
    (((List.finRange 31).map Loc.gpr).all fun l => cycReads.all fun w => !w.overlaps l) = true := by
  decide

/-- `cycReads` holds no SIMD/SVE register (`Z`, its `V` view, `P`). -/
theorem cycReads_disj_simd :
    (((List.finRange 32).map Loc.z ++ (List.finRange 32).map Loc.vlow ++
      (List.finRange 16).map Loc.p).all fun l => cycReads.all fun w => !w.overlaps l) = true := by
  decide

/-- `cycReads` holds neither `NZCV`, `FFR` nor `_PC`. -/
theorem cycReads_disj_flags_ffr_pc :
    (([.nzcv, .field ._FFR, .field ._PC] : List Loc).all
      fun l => cycReads.all fun w => !w.overlaps l && !l.overlaps w) = true := by
  decide

/-- The guard: no PMU-overflow halt is configured (`EDECR.PME = 0`). -/
def PmeOff (s : State) : Prop := _get_EDECR_Type_PME ((Register.EDECR).get s.regs) = 0#1

/-- `p` agrees from every pair of states that agree on a superset `V` of `reads` and have equal
non-register state, when the first meets `G`. -/
def GuardedRequires (G : State → Prop) (reads : List Loc) {α : Type} (p : SailM α) : Prop :=
  ∀ V : List Loc, (∀ l ∈ reads, l ∈ V) → ∀ s t : State, G s → Agree V s.regs t.regs →
    SameNonRegs s t → ResRel V SameNonRegs (p s) (p t)

/-- **D2278(3)**: `__CycleEnd ()` under `PmeOff` is a function of `cycReads`.

This is a per-cycle-end lemma. Using it across two CT0 runs needs the runs to agree on its inputs:
the trace-determined PMU, SPE and BRBE state (`traceReads`) and the observables are ambient
(`CycleAmbient`, not in `cyclePubP`), so that use needs a two-run invariant that this state agrees,
kept by every step and every cycle end (pending Doug, reviewer-2 C1/C2 2026-12-17). -/
def Statement : Prop := GuardedRequires PmeOff cycReads (__CycleEnd ())

/-- The non-timing writes of `__CycleEnd ()` under `PmeOff` (G-data's write summaries of its callees
other than `Halt`, without `timingLocs`): the PMU event counters, overflow flags, accumulator and
threshold record, the BRBE freeze control, the SPE sample counter and events, the interrupt line
`__GIC_Pending`, the event register and the debug resource counts. -/
def obsWrites : List Loc :=
  [.bVector_BitVec_64_32 .PMEVCNTR_EL0, .bVector_BitVec_32_31 ._PMEVCNTR, .bBitVec_64 .PMICNTR_EL0,
   .bBitVec_64 .PMOVSSET_EL0, .bBitVec_64 .PMOVSCLR_EL0, .bBitVec_32 ._PMOVSSET,
   .bBitVec_32 ._PMOVSR, .field .PMUEventAccumulator, .field .PMULastThresholdValue,
   .bBitVec_64 .BRBFCR_EL1, .field .SPESampleCounter, .bBitVec_64 .SPESampleEvents,
   .bOption_InterruptID .__GIC_Pending, .bBitVec_1 .EventRegister, .bInt .NUM_BREAKPOINTS,
   .bInt .NUM_WATCHPOINTS, .bInt .__num_ctx_breakpoints]

/-- No observable is a timing location. -/
theorem obsWrites_disj_timing :
    (obsWrites.all fun l => timingLocs.all fun w => !w.overlaps l && !l.overlaps w) = true := by
  decide

/-- **D2278(3), observable form** (Doug D2292): under `PmeOff`, two runs from states that agree on
`cycReads` and on the observables, with equal non-register state, end with the same outcome,
agreement on every non-timing write and equal non-register state. A per-cycle-end lemma: its use
across two runs needs the ambient PMU/SPE/BRBE agreement invariant (see `Statement`). -/
def ObsStatement : Prop :=
  ∀ s t : State, PmeOff s → Agree (cycReads ++ obsWrites) s.regs t.regs → SameNonRegs s t →
    ResRel obsWrites SameNonRegs (__CycleEnd () s) (__CycleEnd () t)

private theorem resRel_mono {α : Type} {V W : List Loc} (sub : ∀ l ∈ W, l ∈ V)
    {M : State → State → Prop} :
    ∀ r r' : EStateM.Result (Sail.Error exception) State α, ResRel V M r r' → ResRel W M r r'
  | .ok _ _, .ok _ _, ⟨e, a, m⟩ => ⟨e, fun l hl => a l (sub l hl), m⟩
  | .error _ _, .error _ _, ⟨e, a, m⟩ => ⟨e, fun l hl => a l (sub l hl), m⟩
  | .ok _ _, .error _ _, h => h.elim
  | .error _ _, .ok _ _, h => h.elim

/-- The observables other than the interrupt line `__GIC_Pending` and the event register, whose
incoming values are environment input (as in T6). -/
def obsPub : List Loc :=
  obsWrites.filter fun l =>
    l != .bOption_InterruptID .__GIC_Pending && l != .bBitVec_1 .EventRegister

/-- **D2278(3), public-observable form** (reviewer-2 C2): as `ObsStatement`, without
`__GIC_Pending` and `EventRegister` in the premise or the conclusion. A per-cycle-end lemma: its use
across two runs needs the ambient PMU/SPE/BRBE agreement invariant (see `Statement`). -/
def ObsPubStatement : Prop :=
  ∀ s t : State, PmeOff s → Agree (cycReads ++ obsPub) s.regs t.regs → SameNonRegs s t →
    ResRel obsPub SameNonRegs (__CycleEnd () s) (__CycleEnd () t)

/-- `obsPub` has neither `__GIC_Pending` nor `EventRegister`. -/
theorem obsPub_no_irq :
    ((obsPub.all fun l =>
        l != .bOption_InterruptID .__GIC_Pending && l != .bBitVec_1 .EventRegister)
      && obsPub.length == 15) = true := by
  decide

/-- The public-observable form follows from `Statement`. -/
theorem obsPubStatement_of_statement (h : Statement) : ObsPubStatement :=
  fun s t g agree rel =>
    resRel_mono (fun _ hl => List.mem_append_right _ hl) _ _
      (h _ (fun _ hl => List.mem_append_left _ hl) s t g agree rel)

/-- The observable form follows from `Statement`. -/
theorem obsStatement_of_statement (h : Statement) : ObsStatement :=
  fun s t g agree rel =>
    resRel_mono (fun _ hl => List.mem_append_right _ hl) _ _
      (h _ (fun _ hl => List.mem_append_left _ hl) s t g agree rel)

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- An unguarded agreement is a guarded one. -/
theorem GuardedRequires.of_requires {G : State → Prop} {reads : List Loc} {α : Type}
    {p : SailM α} (h : ActionRequires reads p) : GuardedRequires G reads p :=
  fun _ mem s t _ agree rel => actionRequires_run h mem s t agree rel

/-- A larger read set keeps an agreement. -/
theorem actionRequires_mono {R R' : List Loc} {α : Type} {p : SailM α}
    (sub : ∀ l ∈ R, l ∈ R') (h : ActionRequires R p) : ActionRequires R' p := by
  unfold ActionRequires
  intro V mem
  exact actionRequires_run h (fun l hl => mem l (sub l hl))

/-! ## The agreement closure over `cycReads` -/

def CycAg {α : Type} (p : SailM α) : Prop := ActionRequires cycReads p

theorem cycClosed : ClosedRL (Agree cycReads) @CycAg := actionRequires_closed cycReads

/-- `PSTATE` reduced to the fields in `pstateReads`. -/
def elNrw (p : ProcState) : ProcState := { (default : ProcState) with EL := p.EL, nRW := p.nRW }

theorem elNrw_agree {V : List Loc} {a b : Regs} (h : Agree V a b)
    (hm : ∀ l ∈ pstateReads, l ∈ V) : elNrw a.PSTATE = elNrw b.PSTATE := by
  have e1 := agree_pstateField h .EL (hm _ (by decide))
  have e2 := agree_pstateField h .nRW (hm _ (by decide))
  simp only [PField.get] at e1 e2
  simp only [elNrw, e1, e2]

/-- A whole-`PSTATE` read whose continuation reads only `EL` and `nRW`. -/
theorem pstate_bind {α : Type} (k : ProcState → SailM α)
    (hk : ∀ p, k p = k (elNrw p)) (h : ∀ p, CycAg (k p)) :
    CycAg (readReg Register.PSTATE >>= k) := by
  show ActionRequires cycReads _
  unfold ActionRequires
  intro V mem a b agree rel
  change ResRel V SameNonRegs (k a.regs.PSTATE a) (k b.regs.PSTATE b)
  rw [hk a.regs.PSTATE, hk b.regs.PSTATE,
    elNrw_agree agree (fun l hl => mem _ (by revert hl; decide +revert))]
  exact actionRequires_run (h _) mem a b agree rel

theorem Auto.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    CycAg (IsFeatureImplemented f) := by
  show ActionRequires cycReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

/-- One step of the `CycAg` closure: an `EL`/`nRW` `PSTATE` read, a named register read (its
location in `cycReads`, by `decide`) or write, a known callee, a primitive, or an unfolding. -/
macro "cyc_step" : tactic => `(tactic| repeat'
  first
  | (refine pstate_bind _ (fun _ => rfl) (fun _ => ?_))
  | ((first | ev_head ArmFull.readReg | ev_head ArmFull.writeReg
                  | ev_head PreSail.readReg | ev_head PreSail.writeReg);
      change ActionRequires cycReads _;
      raw_register_with pstate_subset (by fail "PSTATE is read whole") resolving decide)
  | rl_heads cycClosed resolving (intro _ _ _; fail "unnamed read")
  | ev_known_i IsaWitness.Std.Debug.CycleEnd.Auto
  | rl_prims cycClosed resolving (intro _ _ _; fail "unnamed read")
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

/-! ## Sub-lemma: `SPECycle` -/

/-- The six locations `SPECycle` reads. -/
def speCycReads : List Loc :=
  [.field .FeatureImpl, .bBool .SPESampleInFlight, .bVector_Bool_32 .SPESampleCounterPending,
   .field .SPESampleCounter, .bBitVec_64 .PMBSR_EL1, .bOption_InterruptID .__GIC_Active]

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem speCycReads_sub : ∀ l ∈ speCycReads, l ∈ cycReads := by decide

private def SpeCycAg {α : Type} (p : SailM α) : Prop := ActionRequires speCycReads p

private theorem speCycClosed : ClosedRL (Agree speCycReads) @SpeCycAg :=
  actionRequires_closed speCycReads

private theorem SpeCyc.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    SpeCycAg (IsFeatureImplemented f) := by
  show ActionRequires speCycReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

local macro "spe_cyc_step" : tactic => `(tactic| repeat'
  first
  | ((first | ev_head ArmFull.readReg | ev_head ArmFull.writeReg
                  | ev_head PreSail.readReg | ev_head PreSail.writeReg);
      change ActionRequires speCycReads _;
      raw_register_with pstate_subset (by fail "PSTATE is not read") resolving decide)
  | rl_heads speCycClosed resolving (intro _ _ _; fail "unnamed read")
  | ev_known_i IsaWitness.Std.Debug.CycleEnd.SpeCyc
  | rl_prims speCycClosed resolving (intro _ _ _; fail "unnamed read")
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

private theorem SpeCyc.ArmFull.Functions.SetInterruptRequestLevel (i : InterruptID) (l : Signal) :
    SpeCycAg (SetInterruptRequestLevel i l) := by
  unfold _root_.ArmFull.Functions.SetInterruptRequestLevel
  spe_cyc_step

/-- `SPECycle ()` (the SPE sample counters and the `PMBIRQ` line) is a function of the six
`speCycReads` locations. -/
theorem speCycle_requires : ActionRequires speCycReads (SPECycle ()) := by
  show SpeCycAg _
  unfold SPECycle HaveStatisticalProfiling
  spe_cyc_step

theorem Auto.ArmFull.Functions.SPECycle (u : Unit) : CycAg (SPECycle u) := by
  cases u
  exact actionRequires_mono speCycReads_sub speCycle_requires

end
end IsaWitness.Std.Debug.CycleEnd
