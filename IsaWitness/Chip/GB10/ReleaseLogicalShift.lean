/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ScalarDecodeLiveness
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady

import all IsaWitness.Std.Forms.LogicalShift.Core
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
open IsaWitness.Std.Forms.LogicalShift
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

private theorem logicalBody_ready {Extra : State → Prop} (op : LogicalOp) (invert : Bool)
    (x : Operands) (s : State) (phase : CycleExecReady s) (extra : Extra s)
    (extraAfter : ∀ t, body op invert false x s = .ok () t → Extra t) :
    NoSee (body op invert false x s) ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        (body op invert false x s) := by
  have step := ((cycleExecReady_iff s).1 phase).1
  have source : body op invert false x s = (execProg op invert false x).run s :=
    exec_eq op invert false (id : Operands → Operands) x s step.user.el0
  rw [source]
  simp only [execProg]
  split
  · exact ⟨rfl, phase, extra⟩
  · let bumped := BtiStep.bumpsState Forms.LogicalShift.sites s
    let finish : State := {bumped with regs := writeResult op invert false x bumped.regs}
    have base := cycleExecReady_sameRegs (BtiStep.bumpsState_regs Forms.LogicalShift.sites s) phase
    have finishPhase : CycleExecReady finish :=
      cycleExecReady_writeX64 bumped base x.Rd (result op invert x bumped.regs).1
    have actual : body op invert false x s = .ok () finish := by
      rw [source]
      simp only [execProg, *]
      rfl
    exact ⟨True.intro, finishPhase, extraAfter finish actual⟩

private theorem logicalShift_selected {F real : Type} [SailReal real] {Extra : State → Prop} {form : Form}
    {encode : F → BitVec 32} {prefixSites : List Nat} (op : LogicalOp) (invert : Bool) (operands : F → Operands)
    (dispatch : BtiStep.DecodeEq encode (fun x => body op invert false (operands x)) form.seeIndex prefixSites)
    (receipt : ∀ x s, UserReady form s → Debug.Off s → ThisInstrA64 s.regs → MatchesChipFull gb10 s.regs →
      BttNotReset s.regs → AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s)
    (x : F) (s : State) (phase : CycleExecReady s) (ready : UserReady form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState prefixSites {s with regs := Register.SEE.set form.seeIndex s.regs}
      Extra after ∧ (∀ t, body op invert false (operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  dsimp only
  rw [← word]
  have before := ((cycleExecReady_iff s).1 phase).1
  have see := cycleExecReady_see s form.seeIndex phase
  have after := cycleExecReady_sameRegs (BtiStep.bumpsState_regs prefixSites _) see
  refine ⟨receipt x s ready before.off latch chip before.btt, ?_⟩
  exact gb10_cycleOutcome_of_bti dispatch x s ready before.off latch chip see
    (logicalBody_ready op invert (operands x) _ after extra.1 extra.2)

theorem gb10_andShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : And.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady And.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : And.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3958, 3959] {s with regs := Register.SEE.set And.form.seeIndex s.regs}
      Extra after ∧ (∀ t, body .LogicalOp_AND false false (And.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  logicalShift_selected .LogicalOp_AND false And.operands And.decode_eq
    (fun x s ready off latch chip btt => (gb10_andShift_decodeOutcomes x s ready off latch chip).2 btt)
    x s phase ready latch chip word extra

theorem gb10_orrShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Orr.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Orr.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Orr.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3972, 3973] {s with regs := Register.SEE.set Orr.form.seeIndex s.regs}
      Extra after ∧ (∀ t, body .LogicalOp_ORR false false (Orr.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  logicalShift_selected .LogicalOp_ORR false Orr.operands Orr.decode_eq
    (fun x s ready off latch chip btt => (gb10_orrShift_decodeOutcomes x s ready off latch chip).2 btt)
    x s phase ready latch chip word extra

theorem gb10_bicShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Bic.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Bic.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Bic.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3962, 3963] {s with regs := Register.SEE.set Bic.form.seeIndex s.regs}
      Extra after ∧ (∀ t, body .LogicalOp_AND true false (Bic.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  logicalShift_selected .LogicalOp_AND true Bic.operands Bic.decode_eq
    (fun x s ready off latch chip btt => (gb10_bicShift_decodeOutcomes x s ready off latch chip).2 btt)
    x s phase ready latch chip word extra

theorem gb10_eonShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Eon.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Eon.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Eon.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3966, 3967] {s with regs := Register.SEE.set Eon.form.seeIndex s.regs}
      Extra after ∧ (∀ t, body .LogicalOp_EOR true false (Eon.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  logicalShift_selected .LogicalOp_EOR true Eon.operands Eon.decode_eq
    (fun x s ready off latch chip btt => (gb10_eonShift_decodeOutcomes x s ready off latch chip).2 btt)
    x s phase ready latch chip word extra

theorem gb10_eorShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Eor.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Eor.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Eor.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3968, 3969] {s with regs := Register.SEE.set Eor.form.seeIndex s.regs}
      Extra after ∧ (∀ t, body .LogicalOp_EOR false false (Eor.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  logicalShift_selected .LogicalOp_EOR false Eor.operands Eor.decode_eq
    (fun x s ready off latch chip btt => (gb10_eorShift_decodeOutcomes x s ready off latch chip).2 btt)
    x s phase ready latch chip word extra

theorem gb10_ornShift_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Orn.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Orn.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Orn.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3970, 3971] {s with regs := Register.SEE.set Orn.form.seeIndex s.regs}
      Extra after ∧ (∀ t, body .LogicalOp_ORR true false (Orn.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  logicalShift_selected .LogicalOp_ORR true Orn.operands Orn.decode_eq
    (fun x s ready off latch chip btt => (gb10_ornShift_decodeOutcomes x s ready off latch chip).2 btt)
    x s phase ready latch chip word extra

end IsaWitness.Chip.GB10
end
