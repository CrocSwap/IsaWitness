/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Chip.GB10.ScalarDecodeLiveness
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady

import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
open Forms.AddSubShift
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

private theorem shiftOrdinary {Extra : State → Prop} (sub : Bool) (x : Fields) (s : State)
    (phase : CycleExecReady s) (extra : Extra s)
    (keepsExtra : ∀ t, execBody false sub x s = .ok () t → Extra t) :
    NoSee (execBody false sub x s) ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        (execBody false sub x s) := by
  have step := ((cycleExecReady_iff s).1 phase).1
  have source := exec_eq false sub x s step.user.el0
  rw [source]
  simp only [execProg]
  split
  · exact ⟨rfl, phase, extra⟩
  · let bumped := BtiStep.bumpsState [3918, 3919, 3920] s
    let finish : State := {bumped with regs := writeResult false sub x bumped.regs}
    have phaseBumped : CycleExecReady bumped := by
      obtain ⟨before, security⟩ := (cycleExecReady_iff _).1 phase
      have regs : bumped.regs = s.regs := BtiStep.bumpsState_regs _ _
      exact (cycleExecReady_iff _).2 ⟨CycleReads.stepReady_same_regs regs before, regs.symm ▸ security⟩
    have safeLoc : ∀ l ∈ resultFootprint false x, l = .bInt .SEE ∨ ∃ d, l = .gpr d := by
      intro l member
      simp only [resultFootprint, Bool.false_eq_true, ite_false, List.nil_append] at member
      split at member
      · rename_i lt
        exact Or.inr ⟨⟨x.Rd.toNat, lt⟩, List.mem_singleton.mp member⟩
      · cases member
    have distinct : (resultFootprint false x).Pairwise (fun a b => LocAlg.overlap a b = false) := by
      simp only [resultFootprint, Bool.false_eq_true, ite_false, List.nil_append]
      split <;> simp
    have finishPhase : CycleExecReady finish :=
      cycleExecReady_scalarFrames (resultFootprint false x) bumped (writeResult false sub x)
        phaseBumped safeLoc distinct (result_frames false sub x)
    have actual : execBody false sub x s = .ok () finish := by
      rw [source]
      simp only [execProg, *]
      rfl
    exact ⟨True.intro, finishPhase, keepsExtra finish actual⟩

private theorem shiftSelected {F real : Type} [SailReal real] {Extra : State → Prop} {form : Form}
    {encode : F → BitVec 32} (sub : Bool) (fields : F → Fields)
    (dispatch : BtiStep.DecodeEq encode (fun x => execBody false sub (fields x)) form.seeIndex [])
    (receipt : ∀ x s, UserReady form s → Debug.Off s → ThisInstrA64 s.regs → MatchesChipFull gb10 s.regs →
      BttNotReset s.regs → AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s)
    (x : F) (s : State) (phase : CycleExecReady s) (ready : UserReady form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := {s with regs := Register.SEE.set form.seeIndex s.regs}
      Extra after ∧ (∀ t, execBody false sub (fields x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  dsimp only
  rw [← word]
  have before := ((cycleExecReady_iff s).1 phase).1
  refine ⟨receipt x s ready before.off latch chip before.btt, ?_⟩
  have see := cycleExecReady_see s form.seeIndex phase
  exact gb10_cycleOutcome_of_bti dispatch x s ready before.off latch chip see
    (shiftOrdinary sub (fields x) _ see extra.1 extra.2)

def addSubShiftForm (subtract : Bool) : Form :=
  if subtract then Sub.form else Add.form

def addSubShiftEncode (subtract : Bool) : Fields → BitVec 32 :=
  if subtract then Sub.encode else Add.encode

theorem addSubShiftForm_eq :
    addSubShiftForm false = Add.form ∧ addSubShiftForm true = Sub.form :=
  ⟨rfl, rfl⟩

theorem addSubShiftEncode_eq :
    addSubShiftEncode false = Add.encode ∧ addSubShiftEncode true = Sub.encode :=
  ⟨rfl, rfl⟩

private theorem addSubShift_dispatch (subtract : Bool) :
    BtiStep.DecodeEq (addSubShiftEncode subtract) (execBody false subtract)
      (addSubShiftForm subtract).seeIndex [] := by
  cases subtract
  · exact Add.decode_eq
  · exact Sub.decode_eq

private theorem addSubShift_noSError {real : Type} [SailReal real] (subtract : Bool) (x : Fields) (s : State)
    (ready : UserReady (addSubShiftForm subtract) s) (off : Debug.Off s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) (nonReset : BttNotReset s.regs) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (addSubShiftEncode subtract x)) s := by
  cases subtract
  · exact (gb10_addShift_decodeOutcomes x s ready off latch chip).2 nonReset
  · exact (gb10_subShift_decodeOutcomes x s ready off latch chip).2 nonReset

/-- Non-flag-setting ADD and SUB shifted-register forms preserve the execution
or epilogue phase and exclude SError at the actual latched instruction word. -/
theorem gb10_addSubShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (subtract : Bool) (x : Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady (addSubShiftForm subtract) s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs)
    (word : addSubShiftEncode subtract x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := {s with regs := Register.SEE.set (addSubShiftForm subtract).seeIndex s.regs}
      Extra after ∧ (∀ t, execBody false subtract x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  shiftSelected subtract id (addSubShift_dispatch subtract) (addSubShift_noSError subtract)
    x s phase ready latch chip word extra

end IsaWitness.Chip.GB10
end
