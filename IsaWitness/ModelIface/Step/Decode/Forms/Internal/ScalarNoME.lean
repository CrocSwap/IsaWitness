/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BtiNoSError
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs

import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false


theorem scalarOutcome_of_ok_or_undefined {body : SailM Unit} {s : State}
    (outcome : ∃ t, body s = .ok () t ∨ body s = .error (.User (.Error_Undefined ())) t) :
    NoME body s ∧ NoSee (body s) ∧ AvoidsSErrorAt body s := by
  obtain ⟨t, normal | undefined⟩ := outcome
  · exact ⟨noME_of_ok normal, by rw [normal]; trivial, avoidsSErrorOfOk normal⟩
  · refine ⟨noME_iff.2 ?_, by rw [undefined]; rfl, ?_⟩
    · intro error final failed
      rw [undefined] at failed
      cases failed
      exact ⟨_, rfl⟩
    · intro value final failed
      rw [undefined] at failed
      cases failed

/-- A decoded scalar program supplies both ordinary outcome classifications.
The shared taken-BTI outcome is needed only for no-model-error. -/
theorem scalar_a64_of_bti_program {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {exec : BtiStep.ExecSpec F} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex sites)
    (bodyEq : BtiStep.ExecEq body exec)
    (ordinary : ∀ x state, ∃ t, (exec.prog x).run state = .ok () t ∨
      (exec.prog x).run state = .error (.User (.Error_Undefined ())) t)
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s) :
    let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have el0 : after.regs.PSTATE.EL = 0#2 := by
    dsimp only [after]
    rw [BtiStep.bumpsState_regs]
    exact ready.el0
  have bodyResult := (bodyEq x after el0)
  have checked := scalarOutcome_of_ok_or_undefined (body := body x) (s := after)
      (by simpa only [bodyResult] using ordinary x after)
  have atDispatch := dispatch real x (BitVec.toNat s.regs._PC) s (BtiStep.ready_see form s ready)
  refine ⟨?_, fun nonReset =>
    noSError_a64_bti_at x s ready off nonReset atDispatch (fun _ => ⟨checked.2.2, checked.2.1⟩)⟩
  intro taken
  exact noME_a64_bti_at x s ready off atDispatch ⟨checked.1, checked.2.1⟩
      ((takenBtiEdge_iff after).1 taken)

private theorem decodePrefix_btiFault (f : Form) (sites : List Nat) (s : State) :
    btiFault (BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs}) =
      btiFault s := by
  unfold btiFault haltedAt
  rw [BtiStep.bumpsState_regs]
  rfl

theorem takenBtiEdge_after_of_noFault (form : Form) (sites : List Nat) (s : State)
    (noFault : btiFault s = false) :
    TakenBtiEdge
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}) := by
  apply (takenBtiEdge_iff _).2
  intro _ fault
  rw [decodePrefix_btiFault, noFault] at fault
  cases fault

/-- A compiled ordinary execute program supplies NoME up to the common BTI exception edge. -/
theorem noME_a64_of_bti_program {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {exec : BtiStep.ExecSpec F} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex sites)
    (bodyEq : BtiStep.ExecEq body exec)
    (ordinary : ∀ x state, ∃ t, (exec.prog x).run state = .ok () t ∨
      (exec.prog x).run state = .error (.User (.Error_Undefined ())) t)
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (taken : let after := BtiStep.bumpsState sites { s with regs := Register.SEE.set form.seeIndex s.regs }
      featureAt after.regs .FEAT_BTI = true → btiFault after = true →
      ∃ t, AArch64_BranchTargetException (pcBits after) after = .error
          (.User (.Error_ExceptionTaken ())) t) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti dispatch x s ready off ?_ ?_
  · let after := BtiStep.bumpsState sites { s with regs := Register.SEE.set form.seeIndex s.regs }
    have el0 : after.regs.PSTATE.EL = 0#2 := by
      dsimp only [after]
      rw [BtiStep.bumpsState_regs]
      exact ready.el0
    have bodyResult := bodyEq x after el0
    have checked := scalarOutcome_of_ok_or_undefined (body := body x) (s := after)
        (by simpa only [bodyResult] using ordinary x after)
    exact ⟨checked.1, checked.2.1⟩
  · intro after bti fault
    obtain ⟨t, outcome⟩ := taken bti fault
    exact ⟨_, t, outcome, rfl⟩

theorem noME_a64_of_bti_program_noFault {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {exec : BtiStep.ExecSpec F} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex sites)
    (bodyEq : BtiStep.ExecEq body exec)
    (ordinary : ∀ x state, ∃ t, (exec.prog x).run state = .ok () t ∨
      (exec.prog x).run state = .error (.User (.Error_Undefined ())) t)
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (noFault : btiFault s = false) : NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_of_bti_program dispatch bodyEq ordinary x s ready off ?_
  intro after _ fault
  change btiFault (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs})
      =
    true at fault
  rw [decodePrefix_btiFault, noFault] at fault
  cases fault

private theorem addSubImmediate_returns (flags subtract : Bool) (x : Forms.AddSubImm.Fields)
    (s : State) :
    ∃ t, ((Forms.AddSubImm.execSpec flags subtract).prog x).run s = .ok () t ∨
      ((Forms.AddSubImm.execSpec flags subtract).prog x).run s = .error
          (.User (.Error_Undefined ())) t :=
        by
  simp only [Forms.AddSubImm.execSpec, Forms.AddSubImm.execProg]
  exact ⟨_, Or.inl rfl⟩

private theorem addSubShift_returns (flags subtract : Bool) (x : Forms.AddSubShift.Fields)
    (s : State) :
    ∃ t, ((Forms.AddSubShift.execSpec flags subtract).prog x).run s = .ok () t ∨
      ((Forms.AddSubShift.execSpec flags subtract).prog x).run s = .error
          (.User (.Error_Undefined ())) t :=
        by
  simp only [Forms.AddSubShift.execSpec, Forms.AddSubShift.execProg]
  split
  · exact ⟨_, Or.inr rfl⟩
  · exact ⟨_, Or.inl rfl⟩

private theorem moveWide_returns (op : MoveWideOp) (x : Forms.MoveWide.Fields) (s : State) :
    ∃ t, ((Forms.MoveWide.execSpec op).prog x).run s = .ok () t ∨
      ((Forms.MoveWide.execSpec op).prog x).run s = .error (.User (.Error_Undefined ())) t := by
  simp only [Forms.MoveWide.execSpec, Forms.MoveWide.execProg]
  split
  · exact ⟨_, Or.inr rfl⟩
  · exact ⟨_, Or.inl rfl⟩

private theorem logicalShift_returns {F : Type} (op : LogicalOp)
    (operands : F → Forms.LogicalShift.Operands)
    (x : F) (s : State) :
    ∃ t, ((Forms.LogicalShift.execSpec op false false operands).prog x).run s = .ok () t ∨
      ((Forms.LogicalShift.execSpec op false false operands).prog x).run s = .error
          (.User (.Error_Undefined ())) t :=
        by
  simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg]
  split
  · exact ⟨_, Or.inr rfl⟩
  · simp only [BtiStep.run_bumps]
    exact ⟨_, Or.inl rfl⟩

private theorem multiply_returns {F : Type} (op : F → Forms.Multiply.Operation)
    (operands : F → Forms.Multiply.Operands) (x : F) (s : State) :
    ∃ t, ((Forms.Multiply.execSpec op operands).prog x).run s = .ok () t ∨
      ((Forms.Multiply.execSpec op operands).prog x).run s = .error (.User (.Error_Undefined ())) t
          :=
        by
  simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg, BtiStep.run_bumps]
  exact ⟨_, Or.inl rfl⟩

theorem addImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Add.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3924] {s with regs := Register.SEE.set Forms.AddSubImm.Add.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Add.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Add.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubImm.Add.decode_eq
    (Forms.AddSubImm.execSpec_eq false false) (addSubImmediate_returns false false) x s ready off

theorem addImm_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Add.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Add.encode x)) s :=
  (addImm_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubImm.Add.form [3924] s noFault)

theorem addsImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubImm.Adds.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3925] {s with regs := Register.SEE.set Forms.AddSubImm.Adds.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Adds.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Adds.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubImm.Adds.decode_eq
    (Forms.AddSubImm.execSpec_eq true false) (addSubImmediate_returns true false) x s ready off

theorem addsImm_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Adds.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Adds.encode x)) s :=
  (addsImm_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubImm.Adds.form [3925] s noFault)

theorem subImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Sub.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3926] {s with regs := Register.SEE.set Forms.AddSubImm.Sub.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Sub.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Sub.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubImm.Sub.decode_eq
    (Forms.AddSubImm.execSpec_eq false true) (addSubImmediate_returns false true) x s ready off

theorem subImm_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Sub.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Sub.encode x)) s :=
  (subImm_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubImm.Sub.form [3926] s noFault)

theorem subsImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubImm.Subs.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3927] {s with regs := Register.SEE.set Forms.AddSubImm.Subs.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Subs.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Subs.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubImm.Subs.decode_eq
    (Forms.AddSubImm.execSpec_eq true true) (addSubImmediate_returns true true) x s ready off

theorem subsImm_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Subs.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Subs.encode x)) s :=
  (subsImm_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubImm.Subs.form [3927] s noFault)

theorem addShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubShift.Add.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Add.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Add.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Add.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubShift.Add.decode_eq
    (Forms.AddSubShift.execSpec_eq false false) (addSubShift_returns false false) x s ready off

theorem addShift_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubShift.Add.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Add.encode x)) s :=
  (addShift_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubShift.Add.form [] s noFault)

theorem addsShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubShift.Adds.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Adds.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Adds.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Adds.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubShift.Adds.decode_eq
    (Forms.AddSubShift.execSpec_eq true false) (addSubShift_returns true false) x s ready off

theorem addsShift_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubShift.Adds.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Adds.encode x)) s :=
  (addsShift_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubShift.Adds.form [] s noFault)

theorem subShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubShift.Sub.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Sub.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Sub.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Sub.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubShift.Sub.decode_eq
    (Forms.AddSubShift.execSpec_eq false true) (addSubShift_returns false true) x s ready off

theorem subShift_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubShift.Sub.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Sub.encode x)) s :=
  (subShift_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubShift.Sub.form [] s noFault)

theorem subsShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubShift.Subs.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Subs.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Subs.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Subs.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.AddSubShift.Subs.decode_eq
    (Forms.AddSubShift.execSpec_eq true true) (addSubShift_returns true true) x s ready off

theorem subsShift_noME_noFault {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields)
    (s : State)
    (ready : UserReady Forms.AddSubShift.Subs.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Subs.encode x)) s :=
  (subsShift_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.AddSubShift.Subs.form [] s noFault)

theorem movk_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movk.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [4659] {s with regs := Register.SEE.set Forms.MoveWide.Movk.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movk.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movk.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.MoveWide.Movk.decode_eq
    (Forms.MoveWide.exec_eq .MoveWideOp_K) (moveWide_returns .MoveWideOp_K) x s ready off

theorem movk_noME_noFault {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movk.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movk.encode x)) s :=
  (movk_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.MoveWide.Movk.form [4659] s noFault)

theorem movz_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movz.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [4661] {s with regs := Register.SEE.set Forms.MoveWide.Movz.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movz.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movz.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.MoveWide.Movz.decode_eq
    (Forms.MoveWide.exec_eq .MoveWideOp_Z) (moveWide_returns .MoveWideOp_Z) x s ready off

theorem movz_noME_noFault {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movz.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movz.encode x)) s :=
  (movz_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.MoveWide.Movz.form [4661] s noFault)

theorem andShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.And.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalShift.And.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3958, 3959] {s with regs := Register.SEE.set Forms.LogicalShift.And.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.And.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.And.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.LogicalShift.And.decode_eq
    (Forms.LogicalShift.exec_eq .LogicalOp_AND false false Forms.LogicalShift.And.operands)
    (logicalShift_returns .LogicalOp_AND Forms.LogicalShift.And.operands) x s ready off

theorem andShift_noME_noFault {real : Type} [SailReal real] (x : Forms.LogicalShift.And.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalShift.And.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.And.encode x)) s :=
  (andShift_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.LogicalShift.And.form [3958, 3959] s noFault)


theorem orrShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Orr.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalShift.Orr.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3972, 3973] {s with regs := Register.SEE.set Forms.LogicalShift.Orr.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Orr.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Orr.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.LogicalShift.Orr.decode_eq
    (Forms.LogicalShift.exec_eq .LogicalOp_ORR false false Forms.LogicalShift.Orr.operands)
    (logicalShift_returns .LogicalOp_ORR Forms.LogicalShift.Orr.operands) x s ready off

theorem orrShift_noME_noFault {real : Type} [SailReal real] (x : Forms.LogicalShift.Orr.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalShift.Orr.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Orr.encode x)) s :=
  (orrShift_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.LogicalShift.Orr.form [3972, 3973] s noFault)


theorem madd_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Madd.Fields)
    (s : State)
    (ready : UserReady Forms.Multiply.Madd.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Madd.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Madd.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Madd.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Multiply.Madd.decode_eq
    (Forms.Multiply.exec_eq Forms.Multiply.Madd.op Forms.Multiply.Madd.operands)
    (multiply_returns Forms.Multiply.Madd.op Forms.Multiply.Madd.operands) x s ready off

theorem madd_noME_noFault {real : Type} [SailReal real] (x : Forms.Multiply.Madd.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Madd.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Madd.encode x)) s :=
  (madd_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Multiply.Madd.form [] s noFault)


theorem umaddl_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Multiply.Umaddl.Fields)
    (s : State)
    (ready : UserReady Forms.Multiply.Umaddl.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Umaddl.form.seeIndex s.regs}) →
      NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Umaddl.encode x) : SailM Unit)
          s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Umaddl.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Multiply.Umaddl.decode_eq
    (Forms.Multiply.exec_eq Forms.Multiply.Umaddl.op Forms.Multiply.Umaddl.operands)
    (multiply_returns Forms.Multiply.Umaddl.op Forms.Multiply.Umaddl.operands) x s ready off

theorem umaddl_noME_noFault {real : Type} [SailReal real] (x : Forms.Multiply.Umaddl.Fields)
    (s : State)
    (ready : UserReady Forms.Multiply.Umaddl.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Umaddl.encode x)) s :=
  (umaddl_decodeOutcomes x s ready off).1
      (takenBtiEdge_after_of_noFault Forms.Multiply.Umaddl.form [] s noFault)


end IsaWitness.Std.UserView.Decode
end
