/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError
public import IsaWitness.Std.Forms.Divide.Sdiv
public import IsaWitness.Std.Forms.Divide.Udiv
import IsaWitness.Std.Forms.AddSubShift.Core

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

private theorem divide_selected {F real : Type} [SailReal real] {Extra : State → Prop}
    {form : Form} {encode : F → BitVec 32} {operands : F → Forms.Divide.Operands} {unsigned : Bool}
    (dispatch : RealBtiStep.DecodeEq encode (fun real _ x => Forms.Divide.body real unsigned (operands x))
      form.seeIndex [])
    (x : F) (s : State) (phase : CycleExecReady s) (ready : UserReady form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : encode x = Register.«__ThisInstr».get s.regs)
    (extra : let after := {s with regs := Register.SEE.set form.seeIndex s.regs}
      ∀ t, Forms.Divide.body real unsigned (operands x) after = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  dsimp only
  rw [← word]
  let after := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have before := ((cycleExecReady_iff s).1 phase).1
  have afterReady : CycleExecReady after := cycleExecReady_see s form.seeIndex phase
  have direct := dispatch real x s.regs._PC.toNat s (BtiStep.ready_see form s ready)
  let bumped := BtiStep.bumpsState Forms.Divide.sites after
  let operand := operands x
  let result := Forms.Divide.result real unsigned operand after.regs
  let final := {bumped with regs := Forms.AddSubShift.writeX64 operand.Rd result after.regs}
  have execution : Forms.Divide.body real unsigned operand after = .ok () final :=
    Forms.Divide.body_run real unsigned operand after
  have bumpedReady := cycleExecReady_sameRegs (BtiStep.bumpsState_regs Forms.Divide.sites after) afterReady
  have finalReady : CycleExecReady final := by
    have h := cycleExecReady_writeX64 bumped bumpedReady operand.Rd result
    exact h
  have resultReady := cycleDecodeOutcome_of_ok (I := fun t => CycleExecReady t ∧ Extra t) (E := CycleEpilogueReady) execution ⟨finalReady, extra final execution⟩
  exact ⟨noSError_a64_bti_at (body := fun y => Forms.Divide.body real unsigned (operands y)) (sites := [])
      x s ready before.off before.btt direct (fun _ => ⟨resultReady.1, resultReady.2.1⟩),
    gb10_cycleOutcome_of_bti_at (form := form) (encode := encode) (body := fun y => Forms.Divide.body real unsigned (operands y)) (sites := []) x s before.off direct latch chip afterReady resultReady.2⟩

theorem gb10_sdiv_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.Divide.Sdiv.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.Divide.Sdiv.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.Divide.Sdiv.encode x = Register.«__ThisInstr».get s.regs)
    (extra : let after := {s with regs := Register.SEE.set Forms.Divide.Sdiv.form.seeIndex s.regs}
      ∀ t, Forms.Divide.body real false (Forms.Divide.Sdiv.operands x) after = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  divide_selected Forms.Divide.Sdiv.decode_eq x s phase ready latch chip word extra

theorem gb10_udiv_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.Divide.Udiv.Fields) (s : State) (phase : CycleExecReady s)
    (ready : UserReady Forms.Divide.Udiv.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.Divide.Udiv.encode x = Register.«__ThisInstr».get s.regs)
    (extra : let after := {s with regs := Register.SEE.set Forms.Divide.Udiv.form.seeIndex s.regs}
      ∀ t, Forms.Divide.body real true (Forms.Divide.Udiv.operands x) after = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  divide_selected Forms.Divide.Udiv.decode_eq x s phase ready latch chip word extra

end IsaWitness.Chip.GB10
