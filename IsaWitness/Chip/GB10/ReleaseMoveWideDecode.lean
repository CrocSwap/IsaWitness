/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDecodeReceipts
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady

import all IsaWitness.Chip.GB10.ReleaseDecodeReceipts
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (writeX64)
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

open Forms.MoveWide in
private theorem moveWide_body_ready {Extra : State → Prop} (op : MoveWideOp) (x : Fields) (s : State)
    (phase : CycleExecReady s) (extra : Extra s)
    (gprFrame : ∀ q : State, CycleExecReady q → ∀ d v,
      CycleExecReady {q with regs := writeX64 d v q.regs})
    (extraAfter : ∀ t, execBody op x s = .ok () t → Extra t) :
    NoSee (execBody op x s) ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (execBody op x s) := by
  have step := ((cycleExecReady_iff s).1 phase).1
  have source := exec_eq op x s step.user.el0
  rw [source]
  simp only [execSpec, execProg]
  split
  · exact ⟨rfl, phase, extra⟩
  · let bumped := bumpState 4658 s
    have phaseBumped : CycleExecReady bumped := by
      obtain ⟨before, security⟩ := (cycleExecReady_iff _).1 phase
      exact (cycleExecReady_iff _).2 ⟨CycleReads.stepReady_same_regs (s := s) (t := bumped) rfl before, security⟩
    let finish : State := {bumped with regs := writeX64 x.Rd (result op x s.regs) bumped.regs}
    have finishPhase := gprFrame bumped phaseBumped x.Rd (result op x s.regs)
    have actual : execBody op x s = .ok () finish := by
      rw [source]
      simp only [execSpec, execProg, *]
      rfl
    exact ⟨True.intro, finishPhase, extraAfter finish actual⟩

open Forms.MoveWide

def moveWideForm : MoveWideOp → Form
  | .MoveWideOp_K => Movk.form
  | .MoveWideOp_N => Movn.form
  | .MoveWideOp_Z => Movz.form

def moveWideEncode : MoveWideOp → Fields → BitVec 32
  | .MoveWideOp_K => Movk.encode
  | .MoveWideOp_N => Movn.encode
  | .MoveWideOp_Z => Movz.encode

def moveWideSites : MoveWideOp → List Nat
  | .MoveWideOp_K => [4659]
  | .MoveWideOp_N => [4660]
  | .MoveWideOp_Z => [4661]

theorem moveWideForm_eq :
    moveWideForm .MoveWideOp_K = Movk.form ∧
    moveWideForm .MoveWideOp_N = Movn.form ∧
    moveWideForm .MoveWideOp_Z = Movz.form :=
  ⟨rfl, rfl, rfl⟩

theorem moveWideEncode_eq :
    moveWideEncode .MoveWideOp_K = Movk.encode ∧
    moveWideEncode .MoveWideOp_N = Movn.encode ∧
    moveWideEncode .MoveWideOp_Z = Movz.encode :=
  ⟨rfl, rfl, rfl⟩

theorem moveWideSites_eq :
    moveWideSites .MoveWideOp_K = [4659] ∧
    moveWideSites .MoveWideOp_N = [4660] ∧
    moveWideSites .MoveWideOp_Z = [4661] :=
  ⟨rfl, rfl, rfl⟩

private theorem moveWide_dispatch (op : MoveWideOp) :
    BtiStep.DecodeEq (moveWideEncode op) (execBody op) (moveWideForm op).seeIndex (moveWideSites op) := by
  cases op with
  | MoveWideOp_K => exact Movk.decode_eq
  | MoveWideOp_N => exact Movn.decode_eq
  | MoveWideOp_Z => exact Movz.decode_eq

private theorem moveWide_noSError {real : Type} [SailReal real]
    (op : MoveWideOp) (x : Fields) (s : State) (ready : UserReady (moveWideForm op) s)
    (off : Debug.Off s) (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (nonReset : BttNotReset s.regs) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (moveWideEncode op x)) s := by
  cases op with
  | MoveWideOp_K => exact (gb10_movk_decodeOutcomes x s ready off latch chip).2 nonReset
  | MoveWideOp_N => exact (gb10_movn_decodeOutcomes x s ready off latch chip).2 nonReset
  | MoveWideOp_Z => exact (gb10_movz_decodeOutcomes x s ready off latch chip).2 nonReset

theorem moveWide_releaseMember (op : MoveWideOp) :
    moveWideForm op ∈ releaseDecodeReceipts.map Prod.fst := by
  apply List.mem_iff_getElem.2
  cases op with
  | MoveWideOp_K => exact ⟨6, by decide, rfl⟩
  | MoveWideOp_N => exact ⟨39, by decide, rfl⟩
  | MoveWideOp_Z => exact ⟨7, by decide, rfl⟩

/-- The three MoveWide forms supply SError exclusion and cycle readiness
at the value recorded in the A64 instruction latch. Program facts are
carried at the actual decoder prefix and successful body result. -/
theorem gb10_moveWide_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (op : MoveWideOp) (x : Fields) (s : State)
    (phase : CycleExecReady s) (ready : UserReady (moveWideForm op) s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : moveWideEncode op x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState (moveWideSites op)
        {s with regs := Register.SEE.set (moveWideForm op).seeIndex s.regs}
      Extra after ∧ (∀ t, execBody op x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  dsimp only
  rw [← word]
  have before := ((cycleExecReady_iff s).1 phase).1
  refine ⟨moveWide_noSError op x s ready before.off latch chip before.btt, ?_⟩
  have seeReady := cycleExecReady_see s (moveWideForm op).seeIndex phase
  refine gb10_cycleOutcome_of_bti (moveWide_dispatch op) x s ready before.off latch chip seeReady ?_
  dsimp only at extra ⊢
  let afterSee : State := {s with regs := Register.SEE.set (moveWideForm op).seeIndex s.regs}
  let after := BtiStep.bumpsState (moveWideSites op) afterSee
  have same : after.regs = afterSee.regs := BtiStep.bumpsState_regs _ _
  have afterReady : CycleExecReady after := by
    obtain ⟨step, security⟩ := (cycleExecReady_iff _).1 seeReady
    exact (cycleExecReady_iff _).2 ⟨CycleReads.stepReady_same_regs same step, same.symm ▸ security⟩
  exact moveWide_body_ready op x after afterReady extra.1 cycleExecReady_writeX64 extra.2

end IsaWitness.Chip.GB10
end
