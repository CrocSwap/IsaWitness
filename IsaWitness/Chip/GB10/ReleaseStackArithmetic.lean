/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Chip.GB10.ScalarDecodeLiveness
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError

import all IsaWitness.Std.Forms.AddSubImm.Core
import all IsaWitness.Std.Forms.AddSubExtend.Core

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (writeX64)
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

private theorem writeDst_ready (s : State) (dst : BitVec 5) (value : BitVec 64) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Forms.AddSubImm.writeDst false dst value s.regs} := by
  by_cases general : dst.toNat < 31
  · have nonZero : dst.toNat ≠ 31 := by omega
    have eq : Forms.AddSubImm.writeDst false dst value s.regs = writeX64 dst value s.regs := by
      simp [Forms.AddSubImm.writeDst, writeX64, general, nonZero, Forms.AddSubImm.setIf_eq _ _ _ general]
    rw [eq]
    exact cycleExecReady_writeX64 s phase dst value
  · rw [Forms.AddSubImm.writeDst, dite_eq_right general]
    exact cycleExecReady_writeSP_EL0 s value phase

open Forms.AddSubImm in
private theorem addSubImm_body_outcome {Extra : State → Prop} (subtract : Bool) (x : Fields)
    (s : State) (phase : CycleExecReady s) (_ : Extra s)
    (extraAfter : ∀ t, execBody false subtract x s = .ok () t → Extra t) :
    AvoidsSErrorAt (execBody false subtract x) s ∧ NoSee (execBody false subtract x s) ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        (execBody false subtract x s) := by
  let after := BtiStep.bumpsState [3921, 3922, 3923] s
  let t := {after with regs := writeResult false subtract x after.regs}
  have source := execSpec_eq false subtract x s ((cycleExecReady_iff s).1 phase).1.user.el0
  have actual : execBody false subtract x s = .ok () t := by rw [source]; rfl
  have base := cycleExecReady_sameRegs (BtiStep.bumpsState_regs [3921, 3922, 3923] s) phase
  have destination : CycleExecReady t :=
    writeDst_ready after x.Rd (result false subtract x after.regs).1 base
  exact cycleDecodeOutcome_of_ok actual ⟨destination, extraAfter t actual⟩

open Forms.AddSubExtend in
private theorem addSubExtend_body_outcome {Extra : State → Prop} (subtract : Bool) (x : Operands)
    (s : State) (phase : CycleExecReady s) (extra : Extra s)
    (extraAfter : ∀ t, body false subtract x s = .ok () t → Extra t) :
    AvoidsSErrorAt (body false subtract x) s ∧ NoSee (body false subtract x s) ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        (body false subtract x s) := by
  have source : body false subtract x s = (execProg false subtract x).run s :=
    exec_eq false subtract (id : Operands → Operands) x s ((cycleExecReady_iff s).1 phase).1.user.el0
  by_cases invalid : bad x = true
  · have actual : body false subtract x s = .error (.User (.Error_Undefined ())) s := by
      rw [source]
      simp only [execProg, invalid, ↓reduceIte, Prog.run_raise]
    exact cycleDecodeOutcome_of_undefined actual ⟨phase, extra⟩
  · let after := BtiStep.bumpsState Forms.AddSubExtend.sites s
    let t := {after with regs := writeResult false subtract x after.regs}
    have actual : body false subtract x s = .ok () t := by
      rw [source]
      simp only [execProg, invalid, Bool.false_eq_true, ↓reduceIte]
      rfl
    have base := cycleExecReady_sameRegs (BtiStep.bumpsState_regs Forms.AddSubExtend.sites s) phase
    have destination : CycleExecReady t :=
      writeDst_ready after x.Rd (result subtract x after.regs).1 base
    exact cycleDecodeOutcome_of_ok actual ⟨destination, extraAfter t actual⟩

private theorem stackArithmetic_selected {F real : Type} [SailReal real] {Extra : State → Prop} {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex sites)
    (ordinary : ∀ x s, CycleExecReady s → Extra s → (∀ t, body x s = .ok () t → Extra t) →
      AvoidsSErrorAt (body x) s ∧ NoSee (body x s) ∧
        CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (body x s))
    (x : F) (s : State) (phase : CycleExecReady s) (ready : UserReady form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      Extra after ∧ (∀ t, body x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  dsimp only
  rw [← word]
  have before := ((cycleExecReady_iff s).1 phase).1
  have see := cycleExecReady_see s form.seeIndex phase
  have after := cycleExecReady_sameRegs (BtiStep.bumpsState_regs sites _) see
  have result := ordinary x _ after extra.1 extra.2
  have decoded := dispatch real x s.regs._PC.toNat s (BtiStep.ready_see form s ready)
  exact ⟨noSError_a64_bti_at (body := body) (sites := sites) x s ready before.off before.btt decoded
    (fun _ => ⟨result.1, result.2.1⟩),
    gb10_cycleOutcome_of_bti dispatch x s ready before.off latch chip see result.2⟩

theorem gb10_addImm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubImm.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Forms.AddSubImm.Add.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubImm.Add.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3924] {s with regs := Register.SEE.set Forms.AddSubImm.Add.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubImm.execBody false false x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubImm.Add.decode_eq (addSubImm_body_outcome false) x s phase ready latch chip word extra

theorem gb10_subImm_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubImm.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Forms.AddSubImm.Sub.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubImm.Sub.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [3926] {s with regs := Register.SEE.set Forms.AddSubImm.Sub.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubImm.execBody false true x after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubImm.Sub.decode_eq (addSubImm_body_outcome true) x s phase ready latch chip word extra

theorem gb10_addExtend_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubExtend.Add.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Forms.AddSubExtend.Add.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubExtend.Add.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Add.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubExtend.body false false (Forms.AddSubExtend.Add.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubExtend.Add.decode_eq ((fun x => addSubExtend_body_outcome false (Forms.AddSubExtend.Add.operands x))) x s phase ready latch chip word extra

theorem gb10_subExtend_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Forms.AddSubExtend.Sub.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady Forms.AddSubExtend.Sub.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : Forms.AddSubExtend.Sub.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Sub.form.seeIndex s.regs}
      Extra after ∧ (∀ t, Forms.AddSubExtend.body false true (Forms.AddSubExtend.Sub.operands x) after = .ok () t → Extra t)) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  stackArithmetic_selected Forms.AddSubExtend.Sub.decode_eq ((fun x => addSubExtend_body_outcome true (Forms.AddSubExtend.Sub.operands x))) x s phase ready latch chip word extra

end IsaWitness.Chip.GB10
end
