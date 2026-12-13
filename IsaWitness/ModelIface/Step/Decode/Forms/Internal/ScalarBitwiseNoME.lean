/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.GuardedScalarNoME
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs

public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime

import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

local macro "scalar_result" : tactic => `(tactic|
  repeat' (first | exact ⟨_, Or.inl rfl⟩ | exact ⟨_, Or.inr rfl⟩ | split))

theorem andsShift_decodeOutcomes {real : Type} [SailReal real]
    (x : Forms.LogicalShift.Ands.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Ands.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3960, 3961]
      {s with regs := Register.SEE.set Forms.LogicalShift.Ands.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Ands.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Ands.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.LogicalShift.Ands.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_AND false true Forms.LogicalShift.Ands.operands)
    (by
      intro instruction state
      simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg]
      scalar_result) x s ready off

theorem bicShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Bic.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalShift.Bic.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3962, 3963]
      {s with regs := Register.SEE.set Forms.LogicalShift.Bic.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Bic.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Bic.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.LogicalShift.Bic.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_AND true false Forms.LogicalShift.Bic.operands)
    (by
      intro instruction state
      simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg]
      scalar_result) x s ready off

theorem bicsShift_decodeOutcomes {real : Type} [SailReal real]
    (x : Forms.LogicalShift.Bics.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Bics.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3964, 3965]
      {s with regs := Register.SEE.set Forms.LogicalShift.Bics.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Bics.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Bics.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.LogicalShift.Bics.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_AND true true Forms.LogicalShift.Bics.operands)
    (by
      intro instruction state
      simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg]
      scalar_result) x s ready off

theorem eonShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Eon.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalShift.Eon.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3966, 3967]
      {s with regs := Register.SEE.set Forms.LogicalShift.Eon.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Eon.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Eon.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.LogicalShift.Eon.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_EOR true false Forms.LogicalShift.Eon.operands)
    (by
      intro instruction state
      simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg]
      scalar_result) x s ready off

theorem eorShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Eor.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalShift.Eor.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3968, 3969]
      {s with regs := Register.SEE.set Forms.LogicalShift.Eor.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Eor.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Eor.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.LogicalShift.Eor.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_EOR false false Forms.LogicalShift.Eor.operands)
    (by
      intro instruction state
      simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg]
      scalar_result) x s ready off

theorem ornShift_decodeOutcomes {real : Type} [SailReal real] (x : Forms.LogicalShift.Orn.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalShift.Orn.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3970, 3971]
      {s with regs := Register.SEE.set Forms.LogicalShift.Orn.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Orn.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Orn.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.LogicalShift.Orn.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_ORR true false Forms.LogicalShift.Orn.operands)
    (by
      intro instruction state
      simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg]
      scalar_result) x s ready off

theorem movn_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movn.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [4660]
      {s with regs := Register.SEE.set Forms.MoveWide.Movn.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movn.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movn.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.MoveWide.Movn.decode_eq (Forms.MoveWide.exec_eq .MoveWideOp_N)
    (by
      intro instruction state
      simp only [Forms.MoveWide.execSpec, Forms.MoveWide.execProg]
      scalar_result) x s ready off

theorem andsImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalImm.Ands.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3947, 3948, 3949]
      {s with regs := Register.SEE.set Forms.LogicalImm.Ands.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Ands.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Ands.encode x) : SailM Unit) s) :=
  guarded_scalar_a64_of_bti_program Forms.LogicalImm.Ands.decode_eq
      (Forms.LogicalImm.exec_eq .LogicalOp_AND true)
    (by
      intro instruction state
      simp only [Forms.LogicalImm.execSpec, Forms.LogicalImm.execProg]
      scalar_result) x s ready off

theorem eorImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalImm.Eor.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3950, 3951, 3952]
      {s with regs := Register.SEE.set Forms.LogicalImm.Eor.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Eor.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Eor.encode x) : SailM Unit) s) :=
  guarded_scalar_a64_of_bti_program Forms.LogicalImm.Eor.decode_eq
      (Forms.LogicalImm.exec_eq .LogicalOp_EOR false)
    (by
      intro instruction state
      simp only [Forms.LogicalImm.execSpec, Forms.LogicalImm.execProg]
      scalar_result) x s ready off

theorem orrImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalImm.Orr.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3953, 3954, 3955]
      {s with regs := Register.SEE.set Forms.LogicalImm.Orr.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Orr.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Orr.encode x) : SailM Unit) s) :=
  guarded_scalar_a64_of_bti_program Forms.LogicalImm.Orr.decode_eq
      (Forms.LogicalImm.exec_eq .LogicalOp_ORR false)
    (by
      intro instruction state
      simp only [Forms.LogicalImm.execSpec, Forms.LogicalImm.execProg]
      scalar_result) x s ready off

theorem sbfm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields)
    (s : State)
    (ready : UserReady Forms.Bitfield.Sbfm.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3981, 3982, 3983, 3984]
      {s with regs := Register.SEE.set Forms.Bitfield.Sbfm.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Sbfm.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Sbfm.encode x) : SailM Unit) s) :=
  guarded_scalar_a64_of_bti_program Forms.Bitfield.Sbfm.decode_eq (Forms.Bitfield.exec_eq true true)
    (by
      intro instruction state
      simp only [Forms.Bitfield.execSpec, Forms.Bitfield.execProg]
      scalar_result) x s ready off

theorem rbit_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Reversal.Rbit.Fields)
    (s : State)
    (ready : UserReady Forms.Reversal.Rbit.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState []
      {s with regs := Register.SEE.set Forms.Reversal.Rbit.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rbit.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rbit.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Reversal.Rbit.decode_eq
      (Forms.Reversal.Bit.exec_eq Forms.Reversal.Rbit.operands)
    (by
      intro instruction state
      simp only [Forms.Reversal.Bit.execSpec]
      scalar_result) x s ready off

theorem rev_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Reversal.Rev.Fields) (s : State)
    (ready : UserReady Forms.Reversal.Rev.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState []
      {s with regs := Register.SEE.set Forms.Reversal.Rev.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rev.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rev.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Reversal.Rev.decode_eq
      (Forms.Reversal.Byte.exec_eq Forms.Reversal.Rev.operands)
    (by
      intro instruction state
      simp only [Forms.Reversal.Byte.execSpec, Forms.Reversal.Byte.execProg]
      scalar_result) x s ready off

theorem rev16_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Reversal.Rev16.Fields)
    (s : State)
    (ready : UserReady Forms.Reversal.Rev16.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState []
      {s with regs := Register.SEE.set Forms.Reversal.Rev16.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rev16.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rev16.encode x) : SailM Unit) s) :=
  scalar_a64_of_bti_program Forms.Reversal.Rev16.decode_eq
      (Forms.Reversal.Byte.exec_eq Forms.Reversal.Rev16.operands)
    (by
      intro instruction state
      simp only [Forms.Reversal.Byte.execSpec, Forms.Reversal.Byte.execProg]
      scalar_result) x s ready off


private theorem divide_decodeOutcomes {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {operands : F → Forms.Divide.Operands} {unsigned : Bool}
    (dispatch : RealBtiStep.DecodeEq encode (fun real _ x => Forms.Divide.body real unsigned
                                             (operands x))
      form.seeIndex [])
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s) :
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set form.seeIndex s.regs}
  have el0 : after.regs.PSTATE.EL = 0#2 := by
    rw [show after.regs = Register.SEE.set form.seeIndex s.regs from BtiStep.bumpsState_regs _ _]
    exact ready.el0
  have direct := dispatch real x (BitVec.toNat s.regs._PC) s (BtiStep.ready_see form s ready)
  have normal : ∃ final, Forms.Divide.body real unsigned (operands x) after = .ok () final := by
    have actual : Forms.Divide.body real unsigned (operands x) after =
        ((Forms.Divide.execSpec unsigned operands).prog real x).run after :=
      Forms.Divide.exec_eq unsigned operands real x after el0
    exact ⟨_, actual.trans rfl⟩
  obtain ⟨final, execution⟩ := normal
  have noSee : NoSee (Forms.Divide.body real unsigned (operands x) after) := by rw [execution];
      trivial
  exact ⟨fun taken => noME_a64_bti_at (body := fun y => Forms.Divide.body real unsigned
                                       (operands y)) (sites :=
                                         []) x s ready off direct ⟨noME_of_ok execution, noSee⟩
      ((takenBtiEdge_iff after).1 taken),
    fun btt => noSError_a64_bti_at (body := fun y => Forms.Divide.body real unsigned (operands y))
      (sites := []) x s ready off btt direct (fun _ => ⟨avoidsSErrorOfOk execution, noSee⟩)⟩

theorem sdiv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Divide.Sdiv.Fields) (s : State)
    (ready : UserReady Forms.Divide.Sdiv.form s) (off : Debug.Off s) :
    let after := BtiStep.bumpsState []
        {s with regs := Register.SEE.set Forms.Divide.Sdiv.form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Divide.Sdiv.encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) :=
  divide_decodeOutcomes Forms.Divide.Sdiv.decode_eq x s ready off

theorem udiv_decodeOutcomes {real : Type} [SailReal real] (x : Forms.Divide.Udiv.Fields) (s : State)
    (ready : UserReady Forms.Divide.Udiv.form s) (off : Debug.Off s) :
    let after := BtiStep.bumpsState []
        {s with regs := Register.SEE.set Forms.Divide.Udiv.form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (Forms.Divide.Udiv.encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) :=
  divide_decodeOutcomes Forms.Divide.Udiv.decode_eq x s ready off

end IsaWitness.Std.UserView.Decode
end
