/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.FormsStepSysSimple
public import IsaWitness.ModelIface.Decode.Export.FormsStepSysSimple
public import IsaWitness.ModelIface.Step.Export.TwoRunCycle
import IsaWitness.ModelIface.Step.Export.TwoRunEndCorePc
public import IsaWitness.Forms.Export.TwoRun
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.Base.Tools.HostRegime

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std (State UserReady Loc Agree featureAt btiFault Footprint Prog Call)
open IsaWitness.ModelIface IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Step.TwoRun (endCoreFn endCoreFn_pc_a64
  endFp endCore_frames nonOcc userEnd_run)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace IsaWitness.Release.Export.TwoRunSystemSb
open IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
  (cycleEpilogueReady_iff)

/-- The A64 encoding of `SB` (Speculation Barrier): `0xD50330FF`. -/
@[expose] def sbWord : BitVec 32 := 0xD50330FF#32

/-- Both BTI settings have a ready synthetic state implementing `FEAT_SB`. -/
theorem sb_ready (bt : Bool) : ∃ s : State, UserReady Forms.System.Sb.form s ∧
    featureAt s.regs .FEAT_SB = true ∧ featureAt s.regs .FEAT_BTI = bt ∧
    btiFault s = false := by
  refine ⟨BtiStep.readyState bt, Forms.TwoRun.ReadyState.readyState_ready Forms.System.Sb.form
    (by decide) rfl bt, ?_, Forms.TwoRun.ReadyState.readyState_bti bt, rfl⟩
  apply Forms.TwoRun.ReadyState.readyState_on <;> decide

/-- `SB` (`0xD50330FF`): under `FEAT_SB`, architecturally a no-op on registers, memory, tags,
and choice state (updating only the decode latch `SEE` and appending `.barrier .Barrier_SB ()`
to `events`); without `FEAT_SB`, raises `Error_Undefined`. -/
theorem sb_step {real : Type} [SailReal real] (pc : Int) (s : State)
    (hu : UserReady Forms.System.Sb.form s)
    (hb : btiFault s = false) :
    let v := { s with regs := Register.SEE.set Forms.System.Sb.form.seeIndex s.regs }
    (__DecodeA64 (real := real) pc sbWord : SailM Unit) s =
      if featureAt s.regs .FEAT_SB then
        .ok () { v with events := v.events.push (.barrier (.Barrier_SB ())) }
      else .error (.User (.Error_Undefined ())) v := by
  let v := { s with regs := Register.SEE.set Forms.System.Sb.form.seeIndex s.regs }
  refine Eq.trans (IsaWitness.Export.FormsStep.SysSimple.step_sb (real := real)
    pc s (featureAt s.regs .FEAT_BTI) hu rfl) ?_
  have hv : btiFault v = false := hb
  have he (b : Bool) (p : Prog) : (EodCases.eodW b p).run v = p.run v := by
    cases b
    · rfl
    · simp only [EodCases.eodW, ↓reduceIte, _root_.IsaWitness.Std.Prog.run_test, hv,
        Bool.false_eq_true]
  change (EodCases.eodW _ IsaWitness.Export.FormsStep.SysSimple.sbProg).run v = _
  rw [he, IsaWitness.Export.FormsStep.SysSimple.sbProg, _root_.IsaWitness.Std.Prog.run_test]
  have hf : featureAt v.regs .FEAT_SB = featureAt s.regs .FEAT_SB := rfl
  rw [hf]
  split
  · rw [_root_.IsaWitness.Std.Prog.run_call]
    have hbar : (Call.barrier (.Barrier_SB ())).run v =
        .ok () { v with events := v.events.push (.barrier (.Barrier_SB ())) } := rfl
    rw [hbar]
    exact _root_.IsaWitness.Std.Prog.run_done _
  · exact _root_.IsaWitness.Std.Prog.run_raise _ _

/-- `SB` when `FEAT_SB` is implemented: succeeds with only `SEE` and the barrier event updated. -/
theorem sb_step_ok {real : Type} [SailReal real] (pc : Int) (s : State)
    (hu : UserReady Forms.System.Sb.form s)
    (hb : btiFault s = false)
    (hsb : featureAt s.regs .FEAT_SB = true) :
    let v := { s with regs := Register.SEE.set Forms.System.Sb.form.seeIndex s.regs }
    (__DecodeA64 (real := real) pc sbWord : SailM Unit) s =
      .ok () { v with events := v.events.push (.barrier (.Barrier_SB ())) } := by
  rw [sb_step pc s hu hb, hsb]
  rfl

/-- `SB` when `FEAT_SB` is absent: traps with `Error_Undefined`. -/
theorem sb_step_undef {real : Type} [SailReal real] (pc : Int) (s : State)
    (hu : UserReady Forms.System.Sb.form s)
    (hb : btiFault s = false)
    (hsb : featureAt s.regs .FEAT_SB = false) :
    let v := { s with regs := Register.SEE.set Forms.System.Sb.form.seeIndex s.regs }
    (__DecodeA64 (real := real) pc sbWord : SailM Unit) s =
      .error (.User (.Error_Undefined ())) v := by
  rw [sb_step pc s hu hb, hsb]
  rfl

/-- `SB` decode updates only `SEE` in the register file; every architectural register is framed. -/
theorem sb_frame :
    Footprint.Frames [.bInt .SEE] (Register.SEE.set Forms.System.Sb.form.seeIndex) :=
  BtiStep.see_frames Forms.System.Sb.form.seeIndex

/-- `SB` followed by the cycle epilogue `userEnd` under `FEAT_SB`: advances `_PC` by `4#64`,
preserves every register outside `endFp ++ [.bInt .SEE]`, preserves memory/tags/choiceState,
and appends only `.barrier (.Barrier_SB ())` to `events`. -/
theorem sb_userEnd_step {real : Type} [SailReal real] (pc : Int) (s : State)
    (hu : UserReady Forms.System.Sb.form s)
    (hb : btiFault s = false)
    (hsb : featureAt s.regs .FEAT_SB = true)
    (hnb : Register.__BranchTaken.get s.regs = false)
    (ha64 : Register.__ThisInstrEnc.get s.regs = __InstrEnc.__A64)
    (hepi : StepInt.CycleEpilogueReady
      { s with
        regs := Register.SEE.set Forms.System.Sb.form.seeIndex s.regs
        events := s.events.push (.barrier (.Barrier_SB ())) }) :
    ∃ u : State,
      (do let _ ← (__DecodeA64 (real := real) pc sbWord : SailM Unit)
          StepInt.userEnd : SailM Unit) s = .ok () u ∧
      u.regs = endCoreFn (Register.SEE.set Forms.System.Sb.form.seeIndex s.regs) ∧
      u.regs._PC = s.regs._PC + 4#64 ∧
      u.mem = s.mem ∧ u.tags = s.tags ∧
      u.events = s.events.push (.barrier (.Barrier_SB ())) ∧
      u.choiceState = s.choiceState := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  let v : State := { s with
    regs := Register.SEE.set Forms.System.Sb.form.seeIndex s.regs
    events := s.events.push (.barrier (.Barrier_SB ())) }
  have hdec : (__DecodeA64 (real := real) pc sbWord : SailM Unit) s = .ok () v :=
    sb_step_ok pc s hu hb hsb
  obtain ⟨u, hend, hregs, hnon⟩ := userEnd_run v hepi
  refine ⟨u, ?_, hregs, ?_, congrArg (fun p => p.1) hnon,
    congrArg (fun p => p.2.1) hnon, congrArg (fun p => p.2.2.1) hnon,
    congrArg (fun p => p.2.2.2) hnon⟩
  · simp only [Bind.bind, EStateM.bind, hdec, hend]
  · rw [hregs]
    exact endCoreFn_pc_a64 v.regs hnb ha64

/-- Every register outside `endFp ++ [.bInt .SEE]` (all GPRs, SP, `PSTATE.DIT`, `PSTATE.SSBS`,
NZCV, FP/SIMD, etc.) is unchanged by `SB` followed by `userEnd`. -/
theorem sb_userEnd_frame (r : Regs) (l : Loc)
    (hl : ∀ w ∈ endFp ++ [.bInt .SEE], w.overlaps l = false) :
    Agree [l] r (endCoreFn (Register.SEE.set Forms.System.Sb.form.seeIndex r)) := by
  have h1 : ∀ w ∈ endFp, w.overlaps l = false := fun w hw => hl w (List.mem_append_left _ hw)
  have h2 : ∀ w ∈ ([Loc.bInt .SEE] : Footprint), w.overlaps l = false := fun w hw =>
    hl w (List.mem_append_right _ hw)
  exact ModelFacts.Model.LocFrame.Alg.Facts.agree_trans
    (ModelFacts.Model.LocFrame.Alg.Facts.agree_of_frames sb_frame h2 r)
    (ModelFacts.Model.LocFrame.Alg.Facts.agree_of_frames endCore_frames h1 _)

/-- Two-run pairing for `SB` under `FEAT_SB`: both runs emit the same `.barrier (.Barrier_SB ())`
event and update only `SEE`, so every public location and public memory byte is preserved. -/
theorem sb_decode_pair {real : Type} [SailReal real] (er : Event → Event)
    (S T : SLab) (pc : Int) (s s' : State)
    (hu : UserReady Forms.System.Sb.form s) (hu' : UserReady Forms.System.Sb.form s')
    (hb : btiFault s = false) (hb' : btiFault s' = false)
    (hsb : featureAt s.regs .FEAT_SB = true) (hsb' : featureAt s'.regs .FEAT_SB = true)
    (hlow : SLow S s s')
    (hp : ∀ l ∈ T.lab.pub, l ∈ S.lab.pub)
    (hm : ∀ a, T.lab.pubMem a → S.lab.pubMem a)
    (hr : ∀ r, S.lab.inv r → T.lab.inv (Register.SEE.set Forms.System.Sb.form.seeIndex r))
    (hs : ∀ v : State, S.sinv v → T.sinv
      { v with
        regs := Register.SEE.set Forms.System.Sb.form.seeIndex v.regs
        events := v.events.push (.barrier (.Barrier_SB ())) }) :
    SPairAt er S T (fun _ _ => True)
      (__DecodeA64 (real := real) pc sbWord : SailM Unit)
      (__DecodeA64 (real := real) pc sbWord) s s' := by
  unfold SPairAt
  rw [sb_step_ok pc s hu hb hsb, sb_step_ok pc s' hu' hb' hsb']
  have ha : Agree T.lab.pub (Register.SEE.set Forms.System.Sb.form.seeIndex s.regs)
      (Register.SEE.set Forms.System.Sb.form.seeIndex s'.regs) := by
    intro l hl
    rcases see_or_misses l with hw | hx
    · exact agree_one (BtiStep.see_agree _ _ _) hw l (List.mem_singleton_self _)
    · exact agree_frames_pair (BtiStep.see_frames _) (BtiStep.see_frames _) hx
        (agree_one hlow.1.regs (hp l hl)) l (List.mem_singleton_self _)
  have hobs : SameObs er s
      { s with regs := Register.SEE.set Forms.System.Sb.form.seeIndex s.regs
               events := s.events.push (.barrier (.Barrier_SB ())) }
      s'
      { s' with regs := Register.SEE.set Forms.System.Sb.form.seeIndex s'.regs
                events := s'.events.push (.barrier (.Barrier_SB ())) } :=
    ⟨[.barrier (.Barrier_SB ())], [.barrier (.Barrier_SB ())],
      by simp [Array.toList_push], by simp [Array.toList_push], rfl⟩
  exact ⟨trivial, hobs,
    ⟨⟨ha, hlow.1.choice, hlow.1.occ, fun a h => hlow.1.mem a (hm a h),
      hr _ hlow.1.inv, hr _ hlow.1.inv'⟩, hs _ hlow.2.1, hs _ hlow.2.2⟩⟩

/-- Non-vacuity witness for `sb_step` / `sb_step_ok`. -/
theorem sb_step_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : Int) (s : State), UserReady Forms.System.Sb.form s ∧
      featureAt s.regs .FEAT_SB = true ∧ btiFault s = false := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, hu, hf, _, hb⟩ := sb_ready true
  exact ⟨R, inst, 0, s, hu, hf, hb⟩

/-- Non-vacuity witness for `sb_decode_pair`. -/
theorem sb_pair_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : Event → Event) (S T : SLab) (_ : Int) (s s' : State),
    (UserReady Forms.System.Sb.form s) ∧ (UserReady Forms.System.Sb.form s') ∧
    (btiFault s = false) ∧ (btiFault s' = false) ∧
    (featureAt s.regs .FEAT_SB = true) ∧ (featureAt s'.regs .FEAT_SB = true) ∧
    (SLow S s s') ∧
    (∀ l ∈ T.lab.pub, l ∈ S.lab.pub) ∧
    (∀ a, T.lab.pubMem a → S.lab.pubMem a) ∧
    (∀ r, S.lab.inv r → T.lab.inv (Register.SEE.set Forms.System.Sb.form.seeIndex r)) ∧
    (∀ v : State, S.sinv v → T.sinv
      { v with
        regs := Register.SEE.set Forms.System.Sb.form.seeIndex v.regs
        events := v.events.push (.barrier (.Barrier_SB ())) }) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, hu, hf, _, hb⟩ := sb_ready true
  let s' := { s with cycleCount := s.cycleCount + 1 }
  let S := SLab.ofLab ⟨[.pstate .SSBS, .pstate .DIT], fun _ => True, fun _ => True⟩
  have hu' : UserReady Forms.System.Sb.form s' :=
    ⟨hu.el0, hu.aarch64, hu.aa64el0, hu.seeLt, hu.seeGe, hu.noAArch32Above,
      hu.implementationParameters, hu.securityEncoding, hu.census⟩
  have ha : Agree S.lab.pub s.regs s'.regs := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · rfl
    · rcases List.mem_cons.mp hl with rfl | hl
      · rfl
      · cases hl
  have hs : SLow S s s' :=
    ⟨⟨ha, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩, trivial, trivial⟩
  exact ⟨R, inst, id, S, S, 0, s, s', hu, hu', hb, hb, hf, hf, hs,
    fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- Non-vacuity witness for `sb_userEnd_step`. -/
theorem sb_userEnd_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : Int) (s : State), UserReady Forms.System.Sb.form s ∧
      featureAt s.regs .FEAT_SB = true ∧ btiFault s = false ∧
      Register.__BranchTaken.get s.regs = false ∧
      Register.__ThisInstrEnc.get s.regs = __InstrEnc.__A64 ∧
      StepInt.CycleEpilogueReady
        { s with
          regs := Register.SEE.set Forms.System.Sb.form.seeIndex s.regs
          events := s.events.push (.barrier (.Barrier_SB ())) } := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨u, hu, hf, _, hb⟩ := sb_ready true
  let s : State := { u with
    regs := { Register.SPESampleInFlight.set false u.regs with
      __BranchTaken := false
      __ThisInstrEnc := __InstrEnc.__A64
      ShouldAdvanceSS := false } }
  have hs : UserReady Forms.System.Sb.form s :=
    ⟨hu.el0, hu.aarch64, hu.aa64el0, hu.seeLt, hu.seeGe, hu.noAArch32Above,
      hu.implementationParameters, hu.securityEncoding,
      ⟨hu.census.debugResources, hu.census.pmuCounters, hu.census.paMax, hu.census.zeroBlock,
       hu.census.brbeRecords, hu.census.rmeDependencies, ⟨hu.census.encoding.res0Walk,
       (hu.census.encoding.mairEncodings.congr rfl rfl rfl rfl rfl rfl), hu.census.encoding.gptConfig,
       hu.census.encoding.realmEL2⟩⟩⟩
  refine ⟨R, inst, 0, s, hs, hf, hb, rfl, rfl, ?_⟩
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact (cycleEpilogueReady_iff _).mpr ⟨rfl, fun h => Bool.noConfusion h⟩

end IsaWitness.Release.Export.TwoRunSystemSb
