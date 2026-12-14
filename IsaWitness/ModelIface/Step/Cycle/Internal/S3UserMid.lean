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
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
import IsaWitness.ModelIface.Step.Cycle.Internal.CyclePmuFrame
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SpePreFrame
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3StepReadyRegs
import IsaWitness.ModelIface.Step.Cycle.Internal.S3ExecSet
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Narrow
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg

public section
noncomputable section

/-! [P] (D903): Proves `userMid_step_pf` for `ModelIface.Step.S3ExecChain.Facts`. -/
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

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hPmu : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [hSpe : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
  [hRun : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
  [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [hRCM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]

private def pwBool : List Loc → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !LocAlg.overlap x y && !LocAlg.overlap y x) && pwBool xs

private theorem pairwise_of_pwBool : ∀ ls, pwBool ls = true →
    ls.Pairwise IsaWitness.Std.Exception.Disj
  | [], _ => .nil
  | x :: xs, h => by
    simp only [pwBool, Bool.and_eq_true] at h
    refine .cons (fun y hy => ?_) (pairwise_of_pwBool xs h.2)
    have hy' := List.all_eq_true.mp h.1 y hy
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy'
    exact hy'

private def midAmbient : Footprint :=
  [.field .PMUEventAccumulator, .bBool .__last_branch_valid, .field .SPESampleOpType,
   .bBitVec_2 .SPESampleClass, .bBitVec_8 .SPESampleSubclass, .bBool .SPESampleSubclassValid,
   .bBitVec_64 .SPESampleEvents, .bVector_BitVec_64_32 .SPESampleAddress,
   .bVector_Bool_32 .SPESampleAddressValid, .bBool .SPESamplePreviousBranchAddressValid,
   .bBitVec_64 .PMICNTR_EL0, .bBitVec_64 .PMOVSSET_EL0, .bBitVec_64 .PMOVSCLR_EL0,
   .bVector_BitVec_64_32 .PMEVCNTR_EL0, .bBitVec_64 .PMCCNTR_EL0]

private theorem userMidFp_eq_append :
    userMidFp = midAmbient ++
      [.field .__BranchTaken, .bBool .__ExclusiveMonitorSet, .field .__ThisInstrEnc,
       .bBitVec_32 .__ThisInstr, .bBitVec_4 .__currentCond] := rfl

private theorem cycleAmbient_eq_split :
    CycleAmbient =
      [.bBitVec_32 ._EDSCR] ++ midAmbient ++ [.bBitVec_64 .BRBFCR_EL1, .bBitVec_64 .BRBTS_EL1] :=
  rfl

private theorem userMidFp_pairwise : userMidFp.Pairwise IsaWitness.Std.Exception.Disj :=
  pairwise_of_pwBool userMidFp (by decide)

private theorem midAmbient_pairwise : midAmbient.Pairwise IsaWitness.Std.Exception.Disj :=
  pairwise_of_pwBool midAmbient (by decide)

private theorem userMidFp_clean_disj :
    ∀ k ∈ S3StepReadyRegs.cleanBranchReads,
      ∀ l ∈ userMidFp, LocAlg.overlap k l = false := by
  have h1 : ∀ k ∈ S3StepReadyRegs.cleanBranchReads.take 24,
      ∀ l ∈ userMidFp, LocAlg.overlap k l = false := by
    have hb : (S3StepReadyRegs.cleanBranchReads.take 24).all
        (fun k => userMidFp.all (fun l => !LocAlg.overlap k l)) = true := by decide
    intro k hk l hl
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hb k hk) l hl
  have h2 : ∀ k ∈ (S3StepReadyRegs.cleanBranchReads.drop 24).take 24,
      ∀ l ∈ userMidFp, LocAlg.overlap k l = false := by
    have hb : ((S3StepReadyRegs.cleanBranchReads.drop 24).take 24).all
        (fun k => userMidFp.all (fun l => !LocAlg.overlap k l)) = true := by decide
    intro k hk l hl
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hb k hk) l hl
  have h3 : ∀ k ∈ (S3StepReadyRegs.cleanBranchReads.drop 24).drop 24,
      ∀ l ∈ userMidFp, LocAlg.overlap k l = false := by
    have hb : ((S3StepReadyRegs.cleanBranchReads.drop 24).drop 24).all
        (fun k => userMidFp.all (fun l => !LocAlg.overlap k l)) = true := by decide
    intro k hk l hl
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hb k hk) l hl
  intro k hk
  rw [← List.take_append_drop 24 S3StepReadyRegs.cleanBranchReads, List.mem_append] at hk
  rcases hk with hk | hk
  · exact h1 k hk
  · rw [← List.take_append_drop 24 (S3StepReadyRegs.cleanBranchReads.drop 24),
      List.mem_append] at hk
    exact hk.elim (h2 k) (h3 k)

private theorem userMidFp_readyEq_disj :
    ∀ k ∈ readyEqLocs ++ [Loc.field .Branchtypetaken],
      ∀ l ∈ userMidFp, LocAlg.overlap k l = false := by
  have hb : (readyEqLocs ++ [Loc.field .Branchtypetaken]).all
      (fun k => userMidFp.all (fun l => !LocAlg.overlap k l)) = true := by decide
  intro k hk l hl
  simpa using List.all_eq_true.mp (List.all_eq_true.mp hb k hk) l hl

private theorem agreeAt_of_restore {fp : Footprint} {before after : Regs}
    (hrest : Footprint.restore fp before after = before)
    {k : Loc} (hd : ∀ l ∈ fp, LocAlg.overlap k l = false) :
    LocAlg.AgreeAt k before after := by
  open Classical in
  let g : Regs → Regs := fun r => if r = before then after else r
  have fr : fp.Frames g := fun r => by
    dsimp only [g]; split
    · next h => subst h; exact hrest
    · exact hRA.restore_self fp r
  have h := S3ExecSet.agree_of_disjoint_pf fr (ls := [k])
    (fun k' hk' l hl => by rw [List.mem_singleton.mp hk']; exact hd l hl)
    before k (List.mem_singleton_self _)
  unfold LocAlg.AgreeAt
  simpa only [g, ↓reduceIte] using h

private theorem restore_userMidFp_of_quiet {before after : Regs}
    (hrest : Footprint.restore CycleAmbient before after = before)
    (hed : Register._EDSCR.get after = Register._EDSCR.get before)
    (hbr : Register.BRBFCR_EL1.get after = Register.BRBFCR_EL1.get before)
    (hbt : Register.BRBTS_EL1.get after = Register.BRBTS_EL1.get before) :
    Footprint.restore userMidFp before after = before := by
  have hed' : Loc.copy (.bBitVec_32 ._EDSCR) before after = after := by
    have h0 : after.bank_BitVec_32 ._EDSCR = before.bank_BitVec_32 ._EDSCR := hed
    simp only [Loc.copy, ← h0, LocAlg.regmap_set_self]
  have hbr_disj : ∀ l ∈ midAmbient, LocAlg.overlap (.bBitVec_64 .BRBFCR_EL1) l = false := by
    have hb : midAmbient.all (fun l => !LocAlg.overlap (.bBitVec_64 .BRBFCR_EL1) l) = true := by
      decide
    intro l hl; simpa using List.all_eq_true.mp hb l hl
  have hbt_disj : ∀ l ∈ midAmbient, LocAlg.overlap (.bBitVec_64 .BRBTS_EL1) l = false := by
    have hb : midAmbient.all (fun l => !LocAlg.overlap (.bBitVec_64 .BRBTS_EL1) l) = true := by
      decide
    intro l hl; simpa using List.all_eq_true.mp hb l hl
  have h1 : Footprint.restore midAmbient before after = before := by
    rw [cycleAmbient_eq_split, hRC.restore_append, hRC.restore_append] at hrest
    simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, hed'] at hrest
    have hmid_br : (Footprint.restore midAmbient before after).bank_BitVec_64 .BRBFCR_EL1 =
        before.bank_BitVec_64 .BRBFCR_EL1 := by
      have h0 := LocAlg.frames_unchanged (g := fun r => Footprint.restore midAmbient before r)
        (fun r => (hRA.restore_restore midAmbient (midAmbient_pairwise.imp (fun h => h.1))
          r before r).trans (hRA.restore_self midAmbient r))
        hbr_disj after
      have h1 := congrArg (fun q : Regs => q.bank_BitVec_64 .BRBFCR_EL1) h0
      simp only [Loc.copy, RegMap.set] at h1
      exact h1.trans hbr
    have hmid_bt : (Footprint.restore midAmbient before after).bank_BitVec_64 .BRBTS_EL1 =
        before.bank_BitVec_64 .BRBTS_EL1 := by
      have h0 := LocAlg.frames_unchanged (g := fun r => Footprint.restore midAmbient before r)
        (fun r => (hRA.restore_restore midAmbient (midAmbient_pairwise.imp (fun h => h.1))
          r before r).trans (hRA.restore_self midAmbient r))
        hbt_disj after
      have h1 := congrArg (fun q : Regs => q.bank_BitVec_64 .BRBTS_EL1) h0
      simp only [Loc.copy, RegMap.set] at h1
      exact h1.trans hbt
    have hc1 : Loc.copy (.bBitVec_64 .BRBFCR_EL1) before
        (Footprint.restore midAmbient before after) =
        Footprint.restore midAmbient before after := by
      simp only [Loc.copy, ← hmid_br, LocAlg.regmap_set_self]
    have hc2 : Loc.copy (.bBitVec_64 .BRBTS_EL1) before
        (Footprint.restore midAmbient before after) =
        Footprint.restore midAmbient before after := by
      simp only [Loc.copy, ← hmid_bt, LocAlg.regmap_set_self]
    change Loc.copy (.bBitVec_64 .BRBTS_EL1) before
        (Loc.copy (.bBitVec_64 .BRBFCR_EL1) before
          (Footprint.restore midAmbient before after)) = before at hrest
    rw [hc1, hc2] at hrest
    exact hrest
  exact hRCM.restore_frame_mono (fun l hl => by
    rw [userMidFp_eq_append]; exact List.mem_append_left _ hl) h1

private theorem cycleExecReady_of_userMidFp {s t : State} (hC : CycleExecReady s)
    (hmem : t.mem = s.mem) (htags : t.tags = s.tags) (hev : t.events = s.events)
    (hrest : Footprint.restore userMidFp s.regs t.regs = s.regs) : CycleExecReady t := by
  have agClean : Agree S3StepReadyRegs.cleanBranchReads s.regs t.regs :=
    fun k hk => agreeAt_of_restore hrest (userMidFp_clean_disj k hk)
  have eqL : ∀ k ∈ readyEqLocs ++ [.field .Branchtypetaken], LocAlg.AgreeAt k s.regs t.regs :=
    fun k hk => agreeAt_of_restore hrest (userMidFp_readyEq_disj k hk)
  have e32 : ∀ key, Loc.bBitVec_32 key ∈ readyEqLocs →
      t.regs.bank_BitVec_32 key = s.regs.bank_BitVec_32 key := fun key hm => by
    have := congrArg (fun q : Regs => q.bank_BitVec_32 key) (eqL _ (List.mem_append_left _ hm))
    simpa [Loc.copy, RegMap.set] using this.symm
  have e64 : ∀ key, Loc.bBitVec_64 key ∈ readyEqLocs →
      t.regs.bank_BitVec_64 key = s.regs.bank_BitVec_64 key := fun key hm => by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 key) (eqL _ (List.mem_append_left _ hm))
    simpa [Loc.copy, RegMap.set] using this.symm
  have eb : t.regs.bank_Bool .SPESampleInFlight = s.regs.bank_Bool .SPESampleInFlight := by
    have := congrArg (fun q : Regs => q.bank_Bool .SPESampleInFlight)
      (eqL (.bBool .SPESampleInFlight) (by simp [readyEqLocs]))
    simpa [Loc.copy, RegMap.set] using this.symm
  have eInt : t.regs.bank_Int .NUM_PMU_COUNTERS = s.regs.bank_Int .NUM_PMU_COUNTERS := by
    have := congrArg (fun q : Regs => q.bank_Int .NUM_PMU_COUNTERS)
      (eqL (.bInt .NUM_PMU_COUNTERS) (by simp [readyEqLocs]))
    simpa [Loc.copy, RegMap.set] using this.symm
  have eEm : t.regs.__emulator_termination_opcode = s.regs.__emulator_termination_opcode := by
    have := congrArg (fun q : Regs => q.__emulator_termination_opcode)
      (eqL (.field .«__emulator_termination_opcode») (by simp [readyEqLocs]))
    simpa [Loc.copy] using this.symm
  have eF : t.regs.FeatureImpl = s.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (eqL (.field .FeatureImpl) (by simp [readyEqLocs]))
    simpa [Loc.copy] using this.symm
  have eBtt : t.regs.Branchtypetaken = s.regs.Branchtypetaken := by
    have := congrArg (fun q : Regs => q.Branchtypetaken)
      (eqL (.field .Branchtypetaken) (List.mem_append_right _ (List.mem_singleton_self _)))
    simpa [Loc.copy] using this.symm
  have eP : t.regs.PSTATE = s.regs.PSTATE :=
    (allPstate_agree agClean (fun l hl => List.mem_append_right _ hl)).symm
  have hMdscr := e64 .MDSCR_EL1 (by simp [readyEqLocs])
  have hEdscr := e32 ._EDSCR (by simp [readyEqLocs])
  have hMdccsr := e64 .MDCCSR_EL0 (by simp [readyEqLocs])
  have hOseccr := e64 .OSECCR_EL1 (by simp [readyEqLocs])
  have hEdecr := e32 .EDECR (by simp [readyEqLocs])
  have hEdesr := e32 .EDESR (by simp [readyEqLocs])
  have hScr3 := e64 .SCR_EL3 (by simp [readyEqLocs])
  have hEdscrB : IsaWitness.Std.Exception.edscrB t.regs =
      IsaWitness.Std.Exception.edscrB s.regs := by
    unfold IsaWitness.Std.Exception.edscrB
    change Sail.BitVec.updateSubrange (t.regs.bank_BitVec_32 ._EDSCR) 30 29
        (BitVec.slice (t.regs.bank_BitVec_64 .MDCCSR_EL0) 29 2) = _
    rw [hEdscr, hMdccsr]; rfl
  obtain ⟨word, edscr, hde, tda, status⟩ := hC.1.off.noHalt.edscr
  have hWord : word = IsaWitness.Std.Exception.edscrB s.regs := by
    obtain ⟨u, hr, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
    rw [hRun.edscr_read_run] at hr
    exact (EStateM.Result.ok.inj hr).1.symm
  have fe : ∀ f, featureAt t.regs f = featureAt s.regs f := fun f => by simp only [featureAt, eF]
  refine ⟨⟨⟨?_, ⟨⟨word, ?_, hde, tda, status⟩, ?_, ?_⟩, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · show _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get t.regs) = 0#1
    have hm : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get s.regs := hMdscr
    rw [hm]; exact hC.1.off.mdscr
  · rw [hWord, ← hEdscrB]; exact hCfg.edscr_answers t
  · obtain ⟨u1, r1, _⟩ := hCfg.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨u2, r2, _⟩ := hC.1.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
    rw [r1] at r2
    have h0 : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 :=
      (EStateM.Result.ok.inj r2).1
    have ht0 : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := hOseccr
    rw [← h0, ← ht0]; exact hCfg.edeccr_answers t
  · show _get_EDECR_Type_RCE (Register.EDECR.get t.regs) = 0#1 ∧
      _get_EDECR_Type_OSUCE (Register.EDECR.get t.regs) = 0#1 ∧
      _get_EDECR_Type_SS (Register.EDECR.get t.regs) = 0#1 ∧
      _get_EDECR_Type_PME (Register.EDECR.get t.regs) = 0#1
    have he : Register.EDECR.get t.regs = Register.EDECR.get s.regs := hEdecr
    rw [he]; exact hC.1.off.noHalt.edecr
  · exact S3StepReadyRegs.answers_of_clean_agree (S3StepReadyRegs.statisticalProfiling_clean ())
      (CycleReads.sp_keep ()) agClean hC.1.off.speOff
  · show Register.SPESampleInFlight.get t.regs = false
    have hb : Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs := eb
    rw [hb]; exact hC.1.off.speIdle
  · rw [eP]
    exact S3StepReadyRegs.answers_of_clean_agree
      (S3StepReadyRegs.branchRecordAllowed_clean s.regs.PSTATE.EL) (S3StepReadyRegs.br_keep_rr _)
      agClean hC.1.off.brbeOff
  · simpa only [eP] using hC.1.user.el0
  · simpa only [eP] using hC.1.user.aarch64
  · simpa only [Regime.noAArch32Above, fe] using hC.1.user.noAArch32Above
  · have hsc : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs := hScr3
    have hs := hC.1.user.securityEncoding
    unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 at hs ⊢
    simp only [fe, hsc]
    exact hs
  · simpa only [fe] using hC.1.user.aa64el0
  · have hp : Register.NUM_PMU_COUNTERS.get t.regs = Register.NUM_PMU_COUNTERS.get s.regs := eInt
    simpa only [PmuCountersWellFormed, hp] using hC.1.user.pmuCounters
  · show Register.__emulator_termination_opcode.get t.regs = none
    have he : Register.__emulator_termination_opcode.get t.regs =
      Register.__emulator_termination_opcode.get s.regs := eEm
    rw [he]; exact hC.1.cycle.emulatorOff
  · show Register.EDESR.get t.regs = 0#32
    have he : Register.EDESR.get t.regs = Register.EDESR.get s.regs := hEdesr
    rw [he]; exact hC.1.cycle.edesrZero
  · unfold BttNotReset; rw [eBtt]; exact hC.1.btt
  · unfold NonSecureCycle
    have hsc : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs := hScr3
    exact ⟨by rw [fe]; exact hC.2.1, by simpa only [Regime.haveEL, fe] using hC.2.2.1,
      by rw [hsc]; exact hC.2.2.2⟩

private theorem defaultCondition_ec (s : State) (enc : __InstrEnc) :
    ∃ c t, __DefaultCond enc s = .ok c t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events := by
  let t := bumpState 7631 s
  have init : (do let l ← occLabel 7631; undefined_bitvector_at l 4 : SailM (BitVec 4)) s =
      .ok (oracleChoiceSource.chooseAt (.bitvector 4) (nextLabel 7631 s) t.choiceState) t := rfl
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok t.regs.PSTATE t := rfl
  have body : IsaWitness.Std.Translate.Proof.Runs (__DefaultCond enc) s (fun _ u => u = t) := by
    unfold __DefaultCond
    refine IsaWitness.Std.Translate.Proof.Runs.bind ⟨_, t, init, ?_⟩
    refine IsaWitness.Std.Translate.Proof.Runs.bind ?_
    apply IsaWitness.Std.Translate.Proof.Runs.ite
    · intro _; exact IsaWitness.Std.Translate.Proof.Runs.pure
        (IsaWitness.Std.Translate.Proof.Runs.pure rfl)
    · intro _
      refine IsaWitness.Std.Translate.Proof.Runs.bind ⟨t.regs.PSTATE, t, read, ?_⟩
      refine IsaWitness.Std.Translate.Proof.Runs.pure ?_
      apply IsaWitness.Std.Translate.Proof.Runs.ite
      · intro _; exact IsaWitness.Std.Translate.Proof.Runs.pure rfl
      · intro _; exact IsaWitness.Std.Translate.Proof.Runs.bind ⟨t.regs.PSTATE, t, read,
          IsaWitness.Std.Translate.Proof.Runs.pure rfl⟩
  obtain ⟨c, u, result, rfl⟩ := body
  exact ⟨c, t, result, rfl, rfl, rfl, rfl⟩

theorem userMid_step_pf (sF : State) (enc : __InstrEnc) (opcode : BitVec 32)
    (hCF : CycleExecReady sF) :
    ∃ sX, userMid enc opcode sF = .ok () sX ∧
      CycleExecReady sX ∧
      sX.mem = sF.mem ∧ sX.tags = sF.tags ∧
      Register.__ThisInstrEnc.get sX.regs = enc ∧
      Register.ShouldAdvanceIT.get sX.regs = Register.ShouldAdvanceIT.get sF.regs ∧
      Footprint.restore userMidFp sF.regs sX.regs = sF.regs := by
  have emulator : __CheckForEmulatorTermination enc opcode sF = .ok () sF := by
    have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) sF =
        .ok none sF := by
      change EStateM.Result.ok (Register.__emulator_termination_opcode.get sF.regs) sF = _
      rw [show Register.__emulator_termination_opcode.get sF.regs = none from
        hCF.1.cycle.emulatorOff]
    simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
  obtain ⟨a, hpmu, hmemA, htagsA, hevA, _, hrestA⟩ :=
    hPmu.pmu_quiet sF hCF.1.off hCF.1.user PMU_EVENT_INST_SPEC
  have hdbgA := success_projection
    (fun s : State => (Register._EDSCR.get s.regs, Register.BRBFCR_EL1.get s.regs,
      Register.BRBTS_EL1.get s.regs)) _
    (CycleExecuteFrames.pmu_readinessDebug PMU_EVENT_INST_SPEC) sF a () hpmu
  have hrfA : Footprint.restore userMidFp sF.regs a.regs = sF.regs :=
    restore_userMidFp_of_quiet hrestA (congrArg Prod.fst hdbgA)
      (congrArg (fun q => q.2.1) hdbgA) (congrArg (fun q => q.2.2) hdbgA)
  have hCa : CycleExecReady a := cycleExecReady_of_userMidFp hCF hmemA htagsA hevA hrfA
  let a1 : State := W Register.__ExclusiveMonitorSet false (W Register.__BranchTaken false a)
  have hrf1 : Footprint.restore userMidFp a.regs a1.regs = a.regs := by
    have hsub : Footprint.Frames [.field .__BranchTaken, .bBool .__ExclusiveMonitorSet]
        (fun r => Register.__ExclusiveMonitorSet.set false (Register.__BranchTaken.set false r)) :=
      fun r => by
        simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
          Register.__ExclusiveMonitorSet, Register.__BranchTaken, Regs.ref_Bool]
        have h : (r.bank_Bool.set .__ExclusiveMonitorSet false).set .__ExclusiveMonitorSet
            (r.bank_Bool .__ExclusiveMonitorSet) = r.bank_Bool := by
          funext k; simp only [RegMap.set]; by_cases hk : k = .__ExclusiveMonitorSet <;> simp [hk]
        rw [h]
    exact hRCM.restore_frame_mono (fun l hl => by
      rw [userMidFp_eq_append]
      apply List.mem_append_right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      rcases hl with rfl | rfl <;> simp) (hsub a.regs)
  have hCa1 : CycleExecReady a1 := cycleExecReady_of_userMidFp hCa rfl rfl rfl hrf1
  obtain ⟨cond, b, hcond, hregsB, hmemB, htagsB, hevB⟩ := defaultCondition_ec a1 enc
  have hCb : CycleExecReady b := ⟨stepReady_of_same ⟨hregsB, hmemB, htagsB, hevB⟩ hCa1.1,
    hregsB ▸ hCa1.2⟩
  let b1 : State := W Register.__currentCond cond
    (W Register.__ThisInstr opcode (W Register.__ThisInstrEnc enc b))
  have hrf2 : Footprint.restore userMidFp b.regs b1.regs = b.regs := by
    have hsub : Footprint.Frames [.field .__ThisInstrEnc, .bBitVec_32 .__ThisInstr,
        .bBitVec_4 .__currentCond]
        (fun r => Register.__currentCond.set cond
          (Register.__ThisInstr.set opcode (Register.__ThisInstrEnc.set enc r))) :=
      fun r => by
        simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
          Register.__currentCond, Register.__ThisInstr, Register.__ThisInstrEnc,
          Regs.ref_BitVec_4, Regs.ref_BitVec_32]
        have h1 : (r.bank_BitVec_32.set .__ThisInstr opcode).set .__ThisInstr
            (r.bank_BitVec_32 .__ThisInstr) = r.bank_BitVec_32 := by
          funext k; simp only [RegMap.set]; by_cases hk : k = .__ThisInstr <;> simp [hk]
        have h2 : (r.bank_BitVec_4.set .__currentCond cond).set .__currentCond
            (r.bank_BitVec_4 .__currentCond) = r.bank_BitVec_4 := by
          funext k; simp only [RegMap.set]; by_cases hk : k = .__currentCond <;> simp [hk]
        rw [h1, h2]
    exact hRCM.restore_frame_mono (fun l hl => by
      rw [userMidFp_eq_append]
      apply List.mem_append_right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      rcases hl with rfl | rfl | rfl <;> simp) (hsub b.regs)
  have hCb1 : CycleExecReady b1 := cycleExecReady_of_userMidFp hCb rfl rfl rfl hrf2
  obtain ⟨sX, hspe, hmemX, htagsX, hevX, _, hrestX⟩ := hSpe.spePre_quiet b1 hCb1.1.off
  have hdbgX := success_projection readinessDebug _ (spePre_readinessDebug_ec ()) b1 sX () hspe
  have hrfX : Footprint.restore userMidFp b1.regs sX.regs = b1.regs :=
    restore_userMidFp_of_quiet hrestX (congrArg Prod.fst hdbgX)
      (congrArg (fun q => q.2.1) hdbgX) (congrArg (fun q => q.2.2) hdbgX)
  have hCX : CycleExecReady sX := cycleExecReady_of_userMidFp hCb1 hmemX htagsX hevX hrfX
  have hrfAll : Footprint.restore userMidFp sF.regs sX.regs = sF.regs := by
    have h1 := hRCM.restore_trans userMidFp_pairwise sF.regs a.regs a1.regs hrfA hrf1
    have h2 : Footprint.restore userMidFp sF.regs b.regs = sF.regs := by rw [hregsB]; exact h1
    have h3 := hRCM.restore_trans userMidFp_pairwise sF.regs b.regs b1.regs h2 hrf2
    exact hRCM.restore_trans userMidFp_pairwise sF.regs b1.regs sX.regs h3 hrfX
  have hEncX : Register.__ThisInstrEnc.get sX.regs = enc := by
    have hdisj : ∀ l ∈ CycleAmbient, LocAlg.overlap (.field .__ThisInstrEnc) l = false := by
      have hb : CycleAmbient.all (fun l => !LocAlg.overlap (.field .__ThisInstrEnc) l) = true := by
        decide
      intro l hl; simpa using List.all_eq_true.mp hb l hl
    have ha := agreeAt_of_restore hrestX hdisj
    have := congrArg (fun q : Regs => q.«__ThisInstrEnc») ha
    simpa [Loc.copy, b1, W, Register.__ThisInstrEnc, Register.__ThisInstr,
      Register.__currentCond] using this.symm
  have hItX : Register.ShouldAdvanceIT.get sX.regs = Register.ShouldAdvanceIT.get sF.regs := by
    have hdisj : ∀ l ∈ userMidFp, LocAlg.overlap (.field .ShouldAdvanceIT) l = false := by
      have hb : userMidFp.all (fun l => !LocAlg.overlap (.field .ShouldAdvanceIT) l) = true := by
        decide
      intro l hl; simpa using List.all_eq_true.mp hb l hl
    have ha := agreeAt_of_restore hrfAll hdisj
    have := congrArg (fun q : Regs => q.ShouldAdvanceIT) ha
    simpa [Loc.copy] using this.symm
  refine ⟨sX, ?_, hCX, hmemX.trans (hmemB.trans hmemA), htagsX.trans (htagsB.trans htagsA),
    hEncX, hItX, hrfAll⟩
  unfold userMid
  simp only [bind, EStateM.bind, emulator, hpmu]
  change (((__DefaultCond enc) >>= fun c =>
    __SetThisInstrDetails enc opcode c >>= fun _ => SPEPreExecution ()) a1) = _
  simp only [bind, EStateM.bind, hcond]
  have details : __SetThisInstrDetails enc opcode cond b = .ok () b1 := rfl
  rw [details]
  exact hspe

end IsaWitness.ModelIface.Step.S3ExecChain
