/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
public import IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.Cycle.Outcome
import IsaWitness.Std.Kit.Pilot.BitFieldSummary

/-!
# S3: the ESB-scoped configuration at the call state

At the cycle start, the ESB-scoped field of the S3 hypotheses gives `PSTATE.A = 0`, an inactive `vESB` branch
and `EDSCR.INTdis = 0b00` when the fetched word is `ESB`. `esbCallFacts_reachExec` and `esbCallFacts_execInvW` carry these three facts to any
call state `u` of the executing form: the cycle prefix, the fetch and the instruction setup keep `PSTATE`,
`FeatureImpl`, `SCR_EL3` and `HCR_EL2` and change `_EDSCR` only in `PipeAdv`; the form's data updates
(`ExecInvW W sX u`, `W ⊆ s3DataLocs`, `W` avoiding `PSTATE.A`) do not touch these registers.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The three register facts at an `ESB` call state. -/
def EsbCallFacts (r : Regs) : Prop :=
  (Register.PSTATE.get r).A = 0#1 ∧
  (SimdAccess.el2At r && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 0#1 &&
    _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get r) == 1#1 &&
    _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get r) == 1#1) = false ∧
  _get_EDSCR_Type_INTdis (Register._EDSCR.get r) = 0#2

/-- `EsbCallFacts` reads only `PSTATE`, `FeatureImpl`, `SCR_EL3`, `HCR_EL2` and the `INTdis` field of `_EDSCR`. -/
theorem esbCallFacts_congr {r r' : Regs} (hP : r'.PSTATE.A = r.PSTATE.A) (hF : r'.FeatureImpl = r.FeatureImpl)
    (hS : Register.SCR_EL3.get r' = Register.SCR_EL3.get r) (hH : Register.HCR_EL2.get r' = Register.HCR_EL2.get r)
    (hI : _get_EDSCR_Type_INTdis (Register._EDSCR.get r') = _get_EDSCR_Type_INTdis (Register._EDSCR.get r))
    (h : EsbCallFacts r) : EsbCallFacts r' := by
  have hel2 : SimdAccess.el2At r' = SimdAccess.el2At r := by
    simp only [SimdAccess.el2At, SimdAccess.hasEL2, SimdAccess.hasEL3, SimdAccess.nonSecure, SimdAccess.secureEL2,
      SimdAccess.secureEL2Allowed, featureAt, Regime.haveEL, hF, hS] <;> rfl
  obtain ⟨hA, hV, hD⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · show r'.PSTATE.A = 0#1; rw [hP]; exact hA
  · rw [hel2, hH]; exact hV
  · rw [hI]; exact hD

/-- The prefix's `PipeAdv` update keeps `INTdis`. -/
theorem intdis_pipe (r : Regs) :
    _get_EDSCR_Type_INTdis (_update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1) =
      _get_EDSCR_Type_INTdis (Register._EDSCR.get r) := by
  simp (config := {decide := true}) [_update_EDSCR_Type_PipeAdv, _get_EDSCR_Type_INTdis, Exception.edscrB,
    IsaWitness.Std.Kit.BitFieldSummary.extract_update_below]

/-- An `ExecInvW` call state agrees with `sX` at every location disjoint from `W`. -/
theorem agreeAt_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) {l : Loc}
    (hd : ∀ l' ∈ W, UserView.LocAlg.overlap l l' = false) : UserView.LocAlg.AgreeAt l u.regs sX.regs := by
  unfold UserView.LocAlg.AgreeAt
  have h := hI.2
  calc l.copy u.regs sX.regs = l.copy u.regs (Footprint.restore W sX.regs u.regs) := by rw [h]
    _ = Footprint.restore W sX.regs (l.copy u.regs u.regs) := UserView.LocAlg.copy_restore_comm hd _ _ _
    _ = sX.regs := by rw [UserView.LocAlg.copy_self, h]

/-- **Cycle start to decode start.** The prefix, the fetch and the instruction setup keep the three facts. -/
theorem esbCallFacts_reachExec {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) (h : EsbCallFacts s.regs) : EsbCallFacts sX.regs := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨_, _, _, hP4, hFI4, _, _, _, _, hSCR4, _⟩ := s4_chain inv s c acc H H.hnoReset s4 drawn hRF
  have hH4 := reachFetch_b64 H hRF .HCR_EL2
  have hE4 : _get_EDSCR_Type_INTdis (Register._EDSCR.get s4.regs) =
      _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) := by
    obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hRF
    have hs0 : s0 = s := cycleDraws_state hdraws
    subst hs0
    have hStep0 : StepReady s0 := userReadyCycle_to_stepReady H.ready H.hnoReset
    have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
    have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
    have hs2 : s2 = s1 := by
      rw [resetCheck_notReset s1 hStep1.btt] at hreset
      exact (EStateM.Result.ok.inj hreset).2.symm
    subst hs2
    have hsPrefEq : s3 = IsaWitness.Std.Kit.Closure.WKeep.W CyclePrefix.pipeRegister () s2 :=
      CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
    have hStepPref : StepReady s3 := by rw [hsPrefEq]; exact CyclePrefix.stepReady_Pipe s2 hStep1
    have hAddrRun := userFetchAddr_run s3 hStepPref.user.aarch64
    have hs4 : s4 = { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
      (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
    subst hs4 hsPrefEq
    show _get_EDSCR_Type_INTdis (_update_EDSCR_Type_PipeAdv (Exception.edscrB s2.regs) 1#1) = _
    rw [intdis_pipe, hSame1.1]
  obtain ⟨w', hEqW, hRegsF, hStepF, _⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have stab : ∀ {α : Type} {p : Regs → α}, SetupStable p → p sX.regs = p s4.regs := fun st =>
    (userMid_stable st sF .__A64 w hStepF hMid).trans (by rw [hRegsF]; exact st.fetch _ _)
  refine esbCallFacts_congr ?_ ?_ ?_ ?_ ?_ h
  · rw [stab setupStable_pstate, hP4]
  · rw [stab setupStable_featureImpl, hFI4]
  · rw [stab setupStable_scrEl3, hSCR4]
  · show sX.regs.bank_BitVec_64 .HCR_EL2 = s.regs.bank_BitVec_64 .HCR_EL2
    rw [stab (setupStable_b64 .HCR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)), hH4]
  · show _get_EDSCR_Type_INTdis (sX.regs.bank_BitVec_32 ._EDSCR) = _
    rw [stab (setupStable_b32 ._EDSCR (by decide))]
    exact hE4

private theorem s3Data_disj_FI : ∀ l ∈ s3DataLocs, UserView.LocAlg.overlap (.field .FeatureImpl) l = false := by
  decide +kernel
private theorem s3Data_disj_SCR : ∀ l ∈ s3DataLocs, UserView.LocAlg.overlap (.bBitVec_64 .SCR_EL3) l = false := by
  decide +kernel
private theorem s3Data_disj_HCR : ∀ l ∈ s3DataLocs, UserView.LocAlg.overlap (.bBitVec_64 .HCR_EL2) l = false := by
  decide +kernel
private theorem s3Data_disj_EDSCR : ∀ l ∈ s3DataLocs, UserView.LocAlg.overlap (.bBitVec_32 ._EDSCR) l = false := by
  decide +kernel

/-- **Decode start to call state.** Data updates inside `W ⊆ s3DataLocs` that avoid `PSTATE.A` keep the
three facts. (`PSTATE.A` is itself a data location: EL0 may write `DAIF`.) -/
theorem esbCallFacts_execInvW {W : Footprint} {sX u : State} (hW : ∀ l ∈ W, l ∈ s3DataLocs)
    (hWA : ∀ l ∈ W, UserView.LocAlg.overlap (.pstate .A) l = false) (hI : ExecInvW W sX u) (h : EsbCallFacts sX.regs) : EsbCallFacts u.regs := by
  have ag : ∀ {l : Loc}, (∀ l' ∈ s3DataLocs, UserView.LocAlg.overlap l l' = false) →
      UserView.LocAlg.AgreeAt l u.regs sX.regs := fun hd =>
    agreeAt_of_execInvW hI (fun l' hl => hd l' (hW l' hl))
  have gA := congrArg (fun r : Regs => r.PSTATE.A) (agreeAt_of_execInvW hI hWA)
  have gF := congrArg (fun r : Regs => r.FeatureImpl) (ag s3Data_disj_FI)
  have gS := congrArg (fun r : Regs => r.bank_BitVec_64 .SCR_EL3) (ag s3Data_disj_SCR)
  have gH := congrArg (fun r : Regs => r.bank_BitVec_64 .HCR_EL2) (ag s3Data_disj_HCR)
  have gE := congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (ag s3Data_disj_EDSCR)
  simp [Loc.copy, PField.set, PField.get] at gA gF gS gH gE
  refine esbCallFacts_congr ?_ ?_ ?_ ?_ ?_ h
  · exact gA
  · exact gF
  · show u.regs.bank_BitVec_64 .SCR_EL3 = sX.regs.bank_BitVec_64 .SCR_EL3
    exact gS
  · show u.regs.bank_BitVec_64 .HCR_EL2 = sX.regs.bank_BitVec_64 .HCR_EL2
    exact gH
  · show _get_EDSCR_Type_INTdis (u.regs.bank_BitVec_32 ._EDSCR) = _get_EDSCR_Type_INTdis (sX.regs.bank_BitVec_32 ._EDSCR)
    rw [gE]

end

end IsaWitness.Std.Cycle.Proof
