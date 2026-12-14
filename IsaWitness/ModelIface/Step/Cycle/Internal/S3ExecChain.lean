/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
import IsaWitness.ModelIface.Step.Cycle.Internal.CyclePending
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttCuts
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3StepReadyRegs
import IsaWitness.ModelIface.Step.Cycle.Internal.S3ExecSet
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Narrow
import IsaWitness.ModelIface.Step.CyclePrefixDefs
import IsaWitness.ModelIface.Step.Fetch.Internal.Fetch
import IsaWitness.ModelIface.Step.Fetch.Internal.CycleFetchScope
import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg

public section
noncomputable section

/-! [P] (D903): Proves `ModelIface.Step.S3ExecChain.Facts` cleanly without `#prop_gen`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

namespace IsaWitness.ModelIface.Step.S3ExecChain
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure.WKeep (W)
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.BitFieldSummary

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hRun : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
  [hFC : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]

private theorem updateSameSlice {w : Nat} (x : BitVec w) (start len : Nat) :
    Sail.BitVec.updateSubrange' x start len (BitVec.slice x start len) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases before : i < start
  · exact getLsbD_update_below _ _ _ _ before
  · by_cases after : start + len ≤ i
    · exact getLsbD_update_above _ _ _ _ after
    · have lower : start ≤ i := by omega
      have inside : i - start < len := by omega
      have back : start + (i - start) = i := by omega
      simp [Sail.BitVec.updateSubrange', BitVec.slice, hi, inside, back]
      cases x[i] <;> simp

private theorem pipeChannel (r : Regs) :
    BitVec.slice (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1) 29 2 =
      BitVec.slice (Register.MDCCSR_EL0.get r) 29 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have few : i = 0 ∨ i = 1 := by omega
  rcases few with rfl | rfl <;>
    simp [BitVec.slice, _update_EDSCR_Type_PipeAdv, IsaWitness.Std.Exception.edscrB,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

private theorem pipeWrite_run (s : State) :
    EDSCR_write (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s.regs) 1#1) s =
      .ok () (W CyclePrefix.pipeRegister () s) := by
  have same := updateSameSlice (Register.MDCCSR_EL0.get s.regs) 29 2
  change Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get s.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2) =
      Register.MDCCSR_EL0.get s.regs at same
  have setSelf : Register.MDCCSR_EL0.set (Register.MDCCSR_EL0.get s.regs) s.regs = s.regs := by
    simp [Register.MDCCSR_EL0, Regs.ref_BitVec_64, LocAlg.regmap_set_self]
  unfold EDSCR_write
  simp only [bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply,
    pipeChannel, same, setSelf]
  rfl

private theorem userPrefix_state_ec {s t : State} {v : __InstrEnc × BitVec 32}
    (hz : EdesrZero s.regs) (result : userPrefix s = .ok v t) :
    t = W CyclePrefix.pipeRegister () s := by
  change StepInt.userPrefix s = .ok v t at result
  rw [userPrefix_eq_core s hz, userPrefixCore_before_debug] at result
  simp only [userPrefixA, bind, EStateM.bind, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, PreSail.undefined_bitvector_at,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    hRun.edscr_read_run, pipeWrite_run, PreSail.readReg_apply, EStateM.Result.ok.injEq] at result
  exact result.2.symm

private theorem resetCheck_notReset (s : State) (h : BttNotReset s.regs) :
    resetCheck s = .ok () s := by
  unfold BttNotReset at h
  have hb : (s.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
    cases hx : s.regs.Branchtypetaken <;> first | exact absurd hx h | rfl
  simp [resetCheck, bind, EStateM.bind, PreSail.readReg_apply, readReg, hb, pure, EStateM.pure]

private theorem pipeHaltFields (word : BitVec 32) :
    let updated := _update_EDSCR_Type_PipeAdv word 1#1
    _get_EDSCR_Type_HDE updated = _get_EDSCR_Type_HDE word ∧
    _get_EDSCR_Type_TDA updated = _get_EDSCR_Type_TDA word ∧
    _get_EDSCR_Type_STATUS updated = _get_EDSCR_Type_STATUS word := by
  simp (config := {decide := true}) [_update_EDSCR_Type_PipeAdv, _get_EDSCR_Type_HDE,
    _get_EDSCR_Type_TDA, _get_EDSCR_Type_STATUS, extract_update_below]

private theorem pipeViewFields (s : State) :
    let updated := IsaWitness.Std.Exception.edscrB (W CyclePrefix.pipeRegister () s).regs
    _get_EDSCR_Type_HDE updated = _get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB s.regs) ∧
    _get_EDSCR_Type_TDA updated = _get_EDSCR_Type_TDA (IsaWitness.Std.Exception.edscrB s.regs) ∧
    _get_EDSCR_Type_STATUS updated =
      _get_EDSCR_Type_STATUS (IsaWitness.Std.Exception.edscrB s.regs) := by
  let raw := _update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s.regs) 1#1
  have overlay := hCfg.edscrHaltFields raw (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
  have pipe := pipeHaltFields (IsaWitness.Std.Exception.edscrB s.regs)
  exact ⟨overlay.1.trans pipe.1, overlay.2.1.trans pipe.2.1, overlay.2.2.trans pipe.2.2⟩

private theorem cycleExecReady_pipe (s : State) (hC : CycleExecReady s) :
    CycleExecReady (W CyclePrefix.pipeRegister () s) := by
  have h := hC.1
  have hns := hC.2
  let t := W CyclePrefix.pipeRegister () s
  have fr : Footprint.Frames [.bBitVec_32 ._EDSCR] (CyclePrefix.pipeRegister.set ()) := by
    intro r
    simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
      CyclePrefix.pipeRegister, Register._EDSCR, Regs.ref_BitVec_32]
    have h : (r.bank_BitVec_32.set ._EDSCR
        (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1)).set
        ._EDSCR (r.bank_BitVec_32 ._EDSCR) = r.bank_BitVec_32 := by
      funext k; simp only [RegMap.set]; by_cases hk : k = ._EDSCR <;> simp [hk]
    rw [h]
  have hd : ∀ k ∈ S3StepReadyRegs.cleanBranchReads,
      LocAlg.overlap k (.bBitVec_32 ._EDSCR) = false := by
    have h1 : ∀ k ∈ S3StepReadyRegs.cleanBranchReads.take 24,
        LocAlg.overlap k (.bBitVec_32 ._EDSCR) = false := by
      have hb : (S3StepReadyRegs.cleanBranchReads.take 24).all
          (fun k => !LocAlg.overlap k (.bBitVec_32 ._EDSCR)) = true := by decide
      intro k hk; simpa using List.all_eq_true.mp hb k hk
    have h2 : ∀ k ∈ (S3StepReadyRegs.cleanBranchReads.drop 24).take 24,
        LocAlg.overlap k (.bBitVec_32 ._EDSCR) = false := by
      have hb : ((S3StepReadyRegs.cleanBranchReads.drop 24).take 24).all
          (fun k => !LocAlg.overlap k (.bBitVec_32 ._EDSCR)) = true := by decide
      intro k hk; simpa using List.all_eq_true.mp hb k hk
    have h3 : ∀ k ∈ (S3StepReadyRegs.cleanBranchReads.drop 24).drop 24,
        LocAlg.overlap k (.bBitVec_32 ._EDSCR) = false := by
      have hb : ((S3StepReadyRegs.cleanBranchReads.drop 24).drop 24).all
          (fun k => !LocAlg.overlap k (.bBitVec_32 ._EDSCR)) = true := by decide
      intro k hk; simpa using List.all_eq_true.mp hb k hk
    intro k hk
    rw [← List.take_append_drop 24 S3StepReadyRegs.cleanBranchReads, List.mem_append] at hk
    rcases hk with hk | hk
    · exact h1 k hk
    · rw [← List.take_append_drop 24 (S3StepReadyRegs.cleanBranchReads.drop 24),
        List.mem_append] at hk
      exact hk.elim (h2 k) (h3 k)
  have ag : Agree S3StepReadyRegs.cleanBranchReads s.regs t.regs :=
    S3ExecSet.agree_of_disjoint_pf fr (fun k hk l hl => by
      rw [List.mem_singleton.mp hl]; exact hd k hk) s.regs
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  have old := hRun.edscr_read_run s
  obtain ⟨u, result, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [old] at result
  have asWord := (EStateM.Result.ok.inj result).1
  have fields := pipeViewFields s
  refine ⟨⟨⟨h.off.mdscr,
      ⟨⟨IsaWitness.Std.Exception.edscrB t.regs, hCfg.edscr_answers t, ?_, ?_, ?_⟩,
        ?_, h.off.noHalt.edecr⟩, ?_, h.off.speIdle, ?_⟩,
      ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
        h.user.aa64el0, h.user.pmuCounters⟩,
      ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩, hns⟩
  · exact fields.1.trans (asWord ▸ hde)
  · exact fields.2.1.trans (asWord ▸ tda)
  · simpa only [show IsaWitness.Std.Exception.edscrB t.regs =
      IsaWitness.Std.Exception.edscrB (W CyclePrefix.pipeRegister () s).regs from rfl,
      fields.2.2, asWord] using status
  · obtain ⟨u1, r1, _⟩ := hCfg.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨u2, r2, _⟩ := h.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
    rw [r1] at r2
    have h0 : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 :=
      (EStateM.Result.ok.inj r2).1
    have ht0 : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := rfl
    rw [← h0, ← ht0]; exact hCfg.edeccr_answers t
  · exact S3StepReadyRegs.answers_of_clean_agree (S3StepReadyRegs.statisticalProfiling_clean ())
      (CycleReads.sp_keep ()) ag h.off.speOff
  · exact S3StepReadyRegs.answers_of_clean_agree
      (S3StepReadyRegs.branchRecordAllowed_clean _) (S3StepReadyRegs.br_keep_rr _) ag h.off.brbeOff

private theorem cycleExecReady_advance (s : State) (hC : CycleExecReady s) :
    CycleExecReady
      { s with regs := { s.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } := by
  let fp : Footprint := [.field .ShouldAdvanceIT, .field .ShouldAdvanceSS]
  let g : Regs → Regs := fun r => { r with ShouldAdvanceIT := false, ShouldAdvanceSS := true }
  have fr : Footprint.Frames fp g := fun r => by cases r; rfl
  have hd : ∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l ∈ fp, LocAlg.overlap k l = false := by
    have hb : (S3Narrow.branchReads ++ readyEqLocs).all
        (fun k => fp.all (fun l => !LocAlg.overlap k l)) = true := by decide
    intro k hk l hl
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hb k hk) l hl
  exact S3ExecSet.cycleExecReady_frames_value_pf fp g fr s hd hC.1.btt hC

theorem reachFetch_step_pf {s s4 : State} {drawn : __InstrEnc × BitVec 32}
    (hC0 : CycleExecReady s) (hreach : ReachFetch s s4 drawn) :
    CycleExecReady s4 ∧ s4.mem = s.mem ∧ s4.tags = s.tags ∧
    s4.regs = { Register._EDSCR.set
        (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s.regs) 1#1) s.regs with
      ShouldAdvanceIT := false, ShouldAdvanceSS := true } := by
  have hStep0 := hC0.1
  have hns0 := hC0.2
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hreach
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  have hC1 : CycleExecReady s1 := ⟨hStep1, hSame1.1.symm ▸ hns0⟩
  have hs2 : s2 = s1 :=
    (EStateM.Result.ok.inj (hreset.symm.trans (resetCheck_notReset s1 hStep1.btt))).2
  subst s2
  have hs3 : s3 = W CyclePrefix.pipeRegister () s1 :=
    userPrefix_state_ec hStep1.cycle.edesrZero hpref
  have hC3 : CycleExecReady s3 := by rw [hs3]; exact cycleExecReady_pipe s1 hC1
  have hStep3 := hC3.1
  have hpc3 : s3.regs._PC = s0.regs._PC := by
    rw [hs3]; exact show s1.regs._PC = s0.regs._PC from congrArg Regs._PC hSame1.1
  have hAddrRun := userFetchAddr_run s3 hStep3.user.aarch64
  rw [hpc3] at hAddrRun
  have hs4 : s4 =
      { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
    (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
  subst hs4
  refine ⟨cycleExecReady_advance s3 hC3, ?_, ?_, ?_⟩
  · exact (congrArg (fun q : State => q.mem) hs3).trans hSame1.2.1
  · exact (congrArg (fun q : State => q.tags) hs3).trans hSame1.2.2.1
  · change { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } = _
    rw [hs3]
    change { Register._EDSCR.set
        (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s1.regs) 1#1) s1.regs
        with ShouldAdvanceIT := false, ShouldAdvanceSS := true } = _
    rw [hSame1.1]

theorem ifetchAcc_scoped_step_pf {s : State} (hC : CycleExecReady s) :
    ∃ a, ifetchAcc s = some a ∧
      a.acctype = .AccessType_IFETCH ∧ a.el = 0#2 ∧
      a.ss = .SS_NonSecure ∧ Translate.accessOf a true = fetchAccess ∧
      a.transactional = false ∧ a.nonfault = false ∧ a.firstfault = false ∧
      a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false := by
  have hStep := hC.1
  have hNonSec := hC.2
  have hSec0 : IsaWitness.Std.Mem.security0 s.regs = .SS_NonSecure := by
    unfold IsaWitness.Std.Mem.security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    rfl
  obtain ⟨a, ha, hf⟩ := ifetchAcc_scoped hStep.user.el0 hStep.user.noAArch32Above
    hStep.user.aa64el0 hStep.user.aarch64 hStep.user.securityEncoding hSec0
  exact ⟨a, ha, hf.kind, hf.el, hf.ss, hf.access, hf.plain.1, hf.plain.2.1, hf.plain.2.2.1,
    hf.plain.2.2.2.1, hf.plain.2.2.2.2.1, hf.plain.2.2.2.2.2⟩

theorem fetch_mapped_regs_step_pf {s4 sF : State} {w : BitVec 32}
    (hC4 : CycleExecReady s4) (scope : FetchScope s4)
    (hword : fetchWord? s4 s4.regs._PC = some w)
    (hF : (__FetchInstr s4.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF) :
    sF.regs = fetchRegs s4 s4.regs._PC ∧ CycleExecReady sF := by
  obtain ⟨t, -, -, -, hrun, -, -, hregs, -⟩ := StepInt.fetchProducer s4 scope w hword
  have ht : t = sF := (EStateM.Result.ok.inj (hrun.symm.trans hF)).2
  subst ht
  refine ⟨hregs, ?_⟩
  let fp : Footprint := [.field .BTypeCompatible, .bBool .__InstructionStep, .bBool .InGuardedPage]
  let gp : Bool := fetchGuarded s4 s4.regs._PC
  let g : Regs → Regs := fun r =>
    Register.InGuardedPage.set gp
      (Register.__InstructionStep.set false (Register.BTypeCompatible.set false r))
  have fr : Footprint.Frames fp g := fun r => by
    simp only [fp, g, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
      Register.InGuardedPage, Register.__InstructionStep, Register.BTypeCompatible,
      Regs.ref_Bool]
    have h : (((r.bank_Bool.set .__InstructionStep false).set .InGuardedPage gp).set
        .__InstructionStep (r.bank_Bool .__InstructionStep)).set .InGuardedPage
        (r.bank_Bool .InGuardedPage) = r.bank_Bool := by
      funext k; simp only [RegMap.set]
      by_cases h1 : k = .InGuardedPage <;> by_cases h2 : k = .__InstructionStep <;> simp [h1, h2]
    rw [h]
  have hd : ∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l ∈ fp, LocAlg.overlap k l = false := by
    have hb : (S3Narrow.branchReads ++ readyEqLocs).all
        (fun k => fp.all (fun l => !LocAlg.overlap k l)) = true := by decide
    intro k hk l hl
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hb k hk) l hl
  have hC' : CycleExecReady { s4 with regs := g s4.regs } :=
    S3ExecSet.cycleExecReady_frames_value_pf fp g fr s4 hd hC4.1.btt hC4
  have hregs' : t.regs = g s4.regs := by
    rw [hregs]; unfold fetchRegs; rfl
  exact ⟨S3StepReadyRegs.stepReady_same_regs_ec hregs' hC'.1, hregs' ▸ hC'.2⟩

end IsaWitness.ModelIface.Step.S3ExecChain
