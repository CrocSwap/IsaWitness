/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S5EndOfInstr
public import IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Cycle.Proof.S5EndOfInstr
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

/-!
# S3 part (f), the form-independent half: retire and end from a ready end state

After a normally ending program at `sR`, the retired-instruction PMU event and `userEnd` succeed, and `userEnd`'s
result is the `EndOfInstructionPost` of `sR` (the PMU event is quiet: it changes no field the post-condition reads).
Premises at `sR`: instruction-step readiness, the non-secure cycle configuration, EL0, and the two instruction-detail
registers (`__ThisInstrEnc = A64`, `ShouldAdvanceIT = false`). The per-form half, that a program's normal end state
meets them, is ct-1's `formRun_ok_cycleExecReady`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleExecuteFrames

namespace IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.Tools.FootprintFrame
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Drive (Same)
public section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `userMid` as in `userMid_ready_config`, also recording the encoding and keeping `ShouldAdvanceIT`. -/
theorem userMid_details (s : State) (enc : __InstrEnc) (opcode : BitVec 32) (h : StepReady s) :
    ∃ t, userMid enc opcode s = .ok () t ∧ StepReady t ∧ cycleConfig t.regs = cycleConfig s.regs ∧
      Register.__ThisInstrEnc.get t.regs = enc ∧
      Register.ShouldAdvanceIT.get t.regs = Register.ShouldAdvanceIT.get s.regs := by
  have emulator : __CheckForEmulatorTermination enc opcode s = .ok () s := by
    have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) s =
        .ok none s := by
      change EStateM.Result.ok (Register.__emulator_termination_opcode.get s.regs) s = _
      rw [show Register.__emulator_termination_opcode.get s.regs = none from h.cycle.emulatorOff]
    simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
  obtain ⟨a, pmu, ha, configA⟩ := pmu_ready_config s h PMU_EVENT_INST_SPEC
  obtain ⟨a', pmu', _, _, _, _, restA⟩ := Debug.Off.pmu_quiet s h.off h.user PMU_EVENT_INST_SPEC
  have haa : a' = a := by rw [pmu] at pmu'; exact (EStateM.Result.ok.inj pmu').2.symm
  subst haa
  obtain ⟨cond, b, condition, hb, regsB⟩ := defaultCond_ready (midFlags a') enc (midFlags_ready a' ha)
  have hrec := recordInstr_ready b enc opcode cond hb
  obtain ⟨t, spe, ht, configT⟩ := spePre_ready_config (recordInstr b enc opcode cond) hrec
  obtain ⟨t', spe', _, _, _, _, restT⟩ := Debug.Off.spePre_quiet _ hrec.off
  have htt : t' = t := by rw [spe] at spe'; exact (EStateM.Result.ok.inj spe').2.symm
  subst htt
  have configRecord : cycleConfig (recordInstr b enc opcode cond).regs = cycleConfig b.regs := rfl
  have configFlags : cycleConfig (midFlags a').regs = cycleConfig a'.regs := rfl
  have configB := (congrArg cycleConfig regsB).trans configFlags
  have itA : Register.ShouldAdvanceIT.get a'.regs = Register.ShouldAdvanceIT.get s.regs := by
    have := congrArg Register.ShouldAdvanceIT.get restA; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have itT : Register.ShouldAdvanceIT.get t'.regs =
      Register.ShouldAdvanceIT.get (recordInstr b enc opcode cond).regs := by
    have := congrArg Register.ShouldAdvanceIT.get restT; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have encT : Register.__ThisInstrEnc.get t'.regs =
      Register.__ThisInstrEnc.get (recordInstr b enc opcode cond).regs := by
    have := congrArg Register.__ThisInstrEnc.get restT; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have itRec : Register.ShouldAdvanceIT.get (recordInstr b enc opcode cond).regs =
      Register.ShouldAdvanceIT.get (midFlags a').regs := by
    change Register.ShouldAdvanceIT.get b.regs = _; rw [regsB]
  refine ⟨t', ?_, ht, configT.trans (configRecord.trans (configB.trans configA)), encT.trans rfl,
    itT.trans (itRec.trans (itA ▸ rfl))⟩
  unfold userMid
  simp only [bind, EStateM.bind, emulator, pmu]
  change (((__DefaultCond enc) >>= fun c =>
    __SetThisInstrDetails enc opcode c >>= fun _ => SPEPreExecution ()) (midFlags a')) = _
  simp only [bind, EStateM.bind, condition]
  have details : __SetThisInstrDetails enc opcode cond b = .ok () (recordInstr b enc opcode cond) := rfl
  rw [details]
  exact spe

end
end IsaWitness.Std.UserView.CycleExecuteFrames

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem nonSecureCycle_iff (r : Regs) : NonSecureCycle r ↔
    featureAt r .FEAT_RME = false ∧ haveEL r EL3 = true ∧ _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) = 1#1 :=
  Iff.rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **S5 (proved end-of-instruction bookkeeping).**
Composes `Debug.Off.spePost_idle_run`, `InGuardedPage ← false`, `PSTATE.BTYPE ← BTypeNext`
(when not ERET), `BTypeNext ← 0`, `_PC ← _PC + 4` (when `!__BranchTaken`), skipped `AArch32_ITAdvance`,
and quiet `SSAdvance` via `UserView.CycleEndRoute.ssAdvance_off_at`. -/
theorem s5_endOfInstruction_off
    (s : State)
    (hoff : Debug.Off s)
    (hel0 : s.regs.PSTATE.EL = 0#2)
    (henc : Register.__ThisInstrEnc.get s.regs = .__A64)
    (hnoIT : Register.ShouldAdvanceIT.get s.regs = false)
    (hssStep : Register.ShouldAdvanceSS.get s.regs = true →
      featureAt s.regs .FEAT_RME = false ∧
      haveEL s.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧
      noAArch32Above s.regs ∧
      featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ t : State, endOfInstruction s = .ok () t ∧ EndOfInstructionPost s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  have hspe := Debug.Off.spePost_idle_run s hoff.speIdle
  have hmdscr : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1 := hoff.mdscr.1
  generalize hE : ((Register.__ThisInstr.get s.regs).extractLsb' 12 20 == 0b11010110100111110000#20) = isEret
  let r1 : Regs := Register.InGuardedPage.set false s.regs
  let r2 : Regs := if !isEret then { r1 with PSTATE := { r1.PSTATE with BTYPE := r1.BTypeNext } } else r1
  let r3 : Regs := Register.BTypeNext.set 0b00#2 r2
  let r4 : Regs := if !Register.__BranchTaken.get s.regs then Register._PC.set (s.regs._PC + 4#64) r3 else r3
  let s4 : State := { s with regs := r4 }
  have hpost4 : EndOfInstructionPost s s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    · intro hne
      have hisF : isEret = false := hE ▸ beq_false_of_ne hne
      dsimp only [s4, r4, r3, r2, r1]; rw [hisF]; cases Register.__BranchTaken.get s.regs <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    · dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hbr3 : Register.__BranchTaken.get r3 = Register.__BranchTaken.get s.regs := by
    dsimp only [r3, r2, r1]; cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have henc3 : Register.__ThisInstrEnc.get r3 = .__A64 := by
    dsimp only [r3, r2, r1]; cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> exact henc
  have hpc3 : r3._PC = s.regs._PC := by
    dsimp only [r3, r2, r1]; cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hit4 : Register.ShouldAdvanceIT.get s4.regs = false := by
    dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> exact hnoIT
  have hed4 : Register._EDSCR.get s4.regs = Register._EDSCR.get s.regs := by
    dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hss4 : Register.ShouldAdvanceSS.get s4.regs = Register.ShouldAdvanceSS.get s.regs := by
    dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
  have hend_eq :
      endOfInstruction s =
        (if Register.ShouldAdvanceSS.get s.regs then SSAdvance () else pure ()) s4 := by
    have hthis1 : Register.__ThisInstr.get r1 = Register.__ThisInstr.get s.regs := rfl
    unfold endOfInstruction
    rw [bind_okS hspe]
    rw [bind_okS (show writeReg Register.InGuardedPage false s = .ok () { s with regs := r1 } from rfl)]
    rw [bind_okS (executingERET_eval { s with regs := r1 })]
    dsimp only
    rw [hthis1]
    have htail :
        (do
          writeReg Register.BTypeNext 0b00#2
          let btaken ← readReg Register.__BranchTaken
          if !btaken then do
            let pc ← readReg Register._PC
            let len ← ThisInstrLength ()
            writeReg Register._PC (Sail.BitVec.extractLsb (BitVec.addInt pc (fdiv_int len 8)) 63 0)
          let advIT ← readReg Register.ShouldAdvanceIT
          if advIT then AArch32_ITAdvance ()
          let advSS ← readReg Register.ShouldAdvanceSS
          if advSS then SSAdvance ()) { s with regs := r2 } =
        (if Register.ShouldAdvanceSS.get s.regs then SSAdvance () else pure ()) s4 := by
      rw [bind_okS (show writeReg Register.BTypeNext 0b00#2 { s with regs := r2 } = .ok () { s with regs := r3 } from rfl)]
      rw [bind_okS (show readReg Register.__BranchTaken { s with regs := r3 } = .ok (Register.__BranchTaken.get s.regs) { s with regs := r3 } from by
        change EStateM.Result.ok (Register.__BranchTaken.get r3) _ = _; rw [hbr3])]
      have htail2 :
          (do
            let advIT ← readReg Register.ShouldAdvanceIT
            if advIT then AArch32_ITAdvance ()
            let advSS ← readReg Register.ShouldAdvanceSS
            if advSS then SSAdvance ()) s4 =
          (if Register.ShouldAdvanceSS.get s.regs then SSAdvance () else pure ()) s4 := by
        rw [bind_okS (show readReg Register.ShouldAdvanceIT s4 = .ok false s4 from by
          change EStateM.Result.ok (Register.ShouldAdvanceIT.get s4.regs) s4 = _; rw [hit4])]
        simp only [Bool.false_eq_true, ite_false]
        rw [bind_okS (show readReg Register.ShouldAdvanceSS s4 = .ok (Register.ShouldAdvanceSS.get s.regs) s4 from by
          change EStateM.Result.ok (Register.ShouldAdvanceSS.get s4.regs) s4 = _; rw [hss4])]
      cases hbt : Register.__BranchTaken.get s.regs
      · simp only [Bool.not_false, ite_true]
        rw [bind_okS (show readReg Register._PC { s with regs := r3 } = .ok s.regs._PC { s with regs := r3 } from by
          change EStateM.Result.ok r3._PC _ = _; rw [hpc3])]
        rw [bind_okS (thisInstrLength_a64 { s with regs := r3 } henc3)]
        rw [add_four_extract]
        have hs4eq : { s with regs := Register._PC.set (s.regs._PC + 4#64) r3 } = s4 := by
          simp only [s4, r4, hbt, Bool.not_false, ite_true]
        rw [bind_okS (show writeReg Register._PC (s.regs._PC + 4#64) { s with regs := r3 } = .ok () s4 from by
          rw [← hs4eq]; rfl)]
        exact htail2
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hs4eq : { s with regs := r3 } = s4 := by
          simp only [s4, r4, hbt, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [hs4eq]
        exact htail2
    cases his : isEret
    · have his0 := his; rw [← hE] at his
      simp only [his, Bool.not_false, ite_true]
      have hr2eq : { s with regs := { r1 with PSTATE := { r1.PSTATE with BTYPE := r1.BTypeNext } } } = { s with regs := r2 } := by
        simp only [r2, his0, Bool.not_false, ite_true]
      rw [bind_okS (show readReg Register.PSTATE { s with regs := r1 } = .ok r1.PSTATE { s with regs := r1 } from rfl)]
      rw [bind_okS (show readReg Register.BTypeNext { s with regs := r1 } = .ok r1.BTypeNext { s with regs := r1 } from rfl)]
      rw [bind_okS (show writeReg Register.PSTATE { r1.PSTATE with BTYPE := r1.BTypeNext } { s with regs := r1 } = .ok () { s with regs := r2 } from by
        rw [← hr2eq]; rfl)]
      exact htail
    · have his0 := his; rw [← hE] at his
      simp only [his, Bool.not_true, Bool.false_eq_true, ite_false]
      have hr2eq : { s with regs := r1 } = { s with regs := r2 } := by
        simp only [r2, his0, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hr2eq]
      exact htail
  rw [hend_eq]
  cases hssv : Register.ShouldAdvanceSS.get s.regs
  · exact ⟨s4, rfl, hpost4, hed4⟩
  · simp only [ite_true]
    obtain ⟨noRme, has3, ns, h32, h64⟩ := hssStep hssv
    have hfeat4 : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by
      dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    have hscr4 : Register.SCR_EL3.get s4.regs = Register.SCR_EL3.get s.regs := by
      dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    have hmd4 : Register.MDSCR_EL1.get s4.regs = Register.MDSCR_EL1.get s.regs := by
      dsimp only [s4, r4, r3, r2, r1]; cases Register.__BranchTaken.get s.regs <;> cases isEret <;> (try simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]) <;> rfl
    have hrunSS := UserView.CycleEndRoute.ssAdvance_off_at s4
      (by rw [hfeat4]; exact noRme)
      (by unfold haveEL at has3 ⊢; simpa [hfeat4] using has3)
      (by rw [hscr4]; exact ns)
      (by unfold noAArch32Above at h32 ⊢; simpa [hfeat4] using h32)
      (by rw [hfeat4]; exact h64)
      (fun h => by exfalso; rw [hpost4.elPreserved, hel0] at h; contradiction)
      (by rw [hmd4]; exact hmdscr)
    obtain ⟨⟨⟩, t, ht, hregs⟩ := hrunSS
    have hnr := ssAdvance_nonReg s4 () t ht
    have hmem : t.mem = s4.mem := congrArg (·.1) hnr
    have htags : t.tags = s4.tags := congrArg (·.2.1) hnr
    have hch : t.choiceState = s4.choiceState := congrArg (·.2.2) hnr
    exact ⟨t, ht,
      ⟨by rw [hregs]; exact hpost4.pcAdvance,
       fun hne => by rw [hregs]; exact hpost4.btypeUpdate hne,
       by rw [hregs]; exact hpost4.btypeNextZero,
       by rw [hregs]; exact hpost4.notGuarded,
       by rw [hregs]; exact hpost4.elPreserved,
       hmem.trans hpost4.memPreserved,
       htags.trans hpost4.tagsPreserved,
       hch.trans hpost4.choicePreserved⟩, by rw [hregs]; exact hed4⟩

end

end IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

private theorem userEnd_eq : (userEnd : SailM Unit) = endOfInstruction := rfl

/-- `Debug.Off` pins the raw `EDSCR.STATUS` to a non-debug value (`EDSCR_read` replaces only bits 30:29). -/
private theorem edscrOk_of_off (s : State) (h : Debug.Off s) :
    (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  obtain ⟨w, hw, _, _, hst⟩ := h.noHalt.edscr
  obtain ⟨t, hrun, _⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  rw [Exception.edscr_read_run] at hrun
  have hwv : w = Exception.edscrB s.regs := (EStateM.Result.ok.inj hrun).1.symm
  subst hwv
  have key : ∀ (raw : BitVec 32) (m : BitVec 2),
      (Sail.BitVec.updateSubrange raw 30 29 m).extractLsb' 0 6 = raw.extractLsb' 0 6 := by
    intro raw m
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.getElem_extractLsb']
    have h29 : decide (i < 29) = true := by simp; omega
    simp only [h29, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
    rcases i with _|_|_|_|_|_|i <;> first | rfl | omega
  have hs : _get_EDSCR_Type_STATUS (Exception.edscrB s.regs) = (Register._EDSCR.get s.regs).extractLsb' 0 6 := by
    unfold Exception.edscrB
    rw [← key (Register._EDSCR.get s.regs) (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)]
    rfl
  rw [hs] at hst
  rcases hst with h1 | h1 <;> rw [h1] <;> decide

public section

/-- **Retire and end (form-independent).** From a ready normal end state `sR` of the instruction's program. -/
theorem retire_of_ready (sR : State) (hstep : StepReady sR) (hns : NonSecureCycle sR.regs)
    (hel0 : sR.regs.PSTATE.EL = 0#2)
    (henc : Register.__ThisInstrEnc.get sR.regs = .__A64)
    (hIT : Register.ShouldAdvanceIT.get sR.regs = false) :
    ∃ sP t, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sR = .ok () sP ∧ userEnd sP = .ok () t ∧
      EndOfInstructionPost sR t ∧ t.regs.PSTATE.EL = 0#2 ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  obtain ⟨sP, hrun, hmem, htags, _hev, hch, hregs⟩ :=
    Debug.Off.pmu_quiet sR hstep.off hstep.user PMU_EVENT_INST_RETIRED
  obtain ⟨sP', hrun', hstepP, hcfgP⟩ := pmu_ready_config sR hstep PMU_EVENT_INST_RETIRED
  have hPP : sP' = sP := by
    rw [hrun] at hrun'; exact (EStateM.Result.ok.inj hrun').2.symm
  subst hPP
  have fPC : sP'.regs._PC = sR.regs._PC := by
    have := congrArg Regs._PC hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fBT : Register.__BranchTaken.get sP'.regs = Register.__BranchTaken.get sR.regs := by
    have := congrArg Register.__BranchTaken.get hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fTI : Register.__ThisInstr.get sP'.regs = Register.__ThisInstr.get sR.regs := by
    have := congrArg Register.__ThisInstr.get hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fBN : Register.BTypeNext.get sP'.regs = Register.BTypeNext.get sR.regs := by
    have := congrArg Register.BTypeNext.get hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fPS : sP'.regs.PSTATE = sR.regs.PSTATE := by
    have := congrArg Regs.PSTATE hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fEnc : Register.__ThisInstrEnc.get sP'.regs = Register.__ThisInstrEnc.get sR.regs := by
    have := congrArg Register.__ThisInstrEnc.get hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fIT : Register.ShouldAdvanceIT.get sP'.regs = Register.ShouldAdvanceIT.get sR.regs := by
    have := congrArg Register.ShouldAdvanceIT.get hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have hnsP : NonSecureCycle sP'.regs := by
    have hc : sP'.regs.FeatureImpl = sR.regs.FeatureImpl ∧ Register.SCR_EL3.get sP'.regs = Register.SCR_EL3.get sR.regs := by
      have := hcfgP; rw [cycleConfig_eq, cycleConfig_eq] at this; exact Prod.ext_iff.mp this
    obtain ⟨h1, h2, h3⟩ := (nonSecureCycle_iff _).1 hns
    refine (nonSecureCycle_iff _).2 ⟨?_, ?_, ?_⟩
    · simpa [featureAt, hc.1] using h1
    · simpa [haveEL, featureAt, hc.1] using h2
    · rw [hc.2]; exact h3
  have hel0P : sP'.regs.PSTATE.EL = 0#2 := by rw [fPS]; exact hel0
  obtain ⟨t, hend, post, hed⟩ := s5_endOfInstruction_off sP' hstepP.off hel0P (by rw [fEnc]; exact henc)
    (by rw [fIT]; exact hIT)
    (fun _ => have h := (nonSecureCycle_iff _).1 hnsP
      ⟨h.1, h.2.1, h.2.2, hstepP.user.noAArch32Above, hstepP.user.aa64el0⟩)
  refine ⟨sP', t, hrun, by rw [userEnd_eq]; exact hend, ?_, by rw [post.elPreserved]; exact hel0P, ?_⟩
  rotate_left
  · rw [hed]; exact edscrOk_of_off sP' hstepP.off
  exact {
    pcAdvance := by rw [post.pcAdvance, fPC, fBT]
    btypeUpdate := fun h => by rw [post.btypeUpdate (by rw [fTI]; exact h), fBN]
    btypeNextZero := post.btypeNextZero
    notGuarded := post.notGuarded
    elPreserved := by rw [post.elPreserved, fPS]
    memPreserved := by rw [post.memPreserved, hmem]
    tagsPreserved := by rw [post.tagsPreserved, htags]
    choicePreserved := by rw [post.choicePreserved, hch] }

end


end IsaWitness.Std.Cycle.Proof
