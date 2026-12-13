module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarNoME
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run

import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The guarded decoder either rejects the word architecturally before BTI, or
runs the actual BTI split and the ordinary program. -/
theorem noME_a64_guarded_bti {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {reject : F → Bool} {sites : List Nat}
    (dispatch : GuardedBtiStep.DecodeEq encode body reject form.seeIndex sites)
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (ordinary : let after := BtiStep.bumpsState sites { s with regs := Register.SEE.set form.seeIndex s.regs }
      (reject x = false) → NoME (body x) after ∧ NoSee (body x after))
    (taken : let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      featureAt after.regs .FEAT_BTI = true → btiFault after = true →
      ∃ e t, AArch64_BranchTargetException (pcBits after) after = .error (.User e) t ∧ IsSEE e =
          false) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have execution := dispatch real x (BitVec.toNat s.regs._PC) s (BtiStep.ready_see form s ready)
  cases rejected : reject x with
  | false =>
    refine noME_a64_bti_at x s ready off ?_ (ordinary rejected) taken
    simpa only [rejected, Bool.false_eq_true, ↓reduceIte] using execution
  | true =>
    have actual : __DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x) s =
        .error (.User (.Error_Undefined ())) after := by
      have raised : (sailThrow (.Error_Undefined ()) : SailM Unit) after =
          .error (.User (.Error_Undefined ())) after := rfl
      have seen : __DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x) s =
          (sailThrow (.Error_Undefined ()) : SailM Unit) after := by
        simpa only [rejected, ↓reduceIte] using execution
      exact seen.trans raised
    have noSee : NoSee (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x) s) := by
      rw [actual]
      rfl
    have routed := (decodeExecute_eq_of_noSee (encode x) s off noSee).trans actual
    apply noME_iff.2
    intro error final failed
    rw [routed] at failed
    cases failed
    exact ⟨_, rfl⟩

/-- A pre-BTI decoder rejection is architectural Undefined. If decoding
continues, the actual post-SEE BTI split supplies both outcome checks. -/
theorem guarded_scalar_a64_of_bti_program {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {reject : F → Bool}
    {sites : List Nat} {exec : BtiStep.ExecSpec F}
    (dispatch : GuardedBtiStep.DecodeEq encode body reject form.seeIndex sites)
    (bodyEq : BtiStep.ExecEq body exec)
    (ordinary : ∀ x state, ∃ t, (exec.prog x).run state = .ok () t ∨
      (exec.prog x).run state = .error (.User (.Error_Undefined ())) t)
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s) :
    let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  let decode := __DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x)
  have execution := dispatch real x (BitVec.toNat s.regs._PC) s (BtiStep.ready_see form s ready)
  cases rejected : reject x with
  | false =>
    have direct : decode s = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) after := by
      simpa only [rejected, Bool.false_eq_true, ↓reduceIte] using execution
    have el0 : after.regs.PSTATE.EL = 0#2 := by
      dsimp only [after]
      rw [BtiStep.bumpsState_regs]
      exact ready.el0
    have executed := bodyEq x after el0
    have checked := scalarOutcome_of_ok_or_undefined (body := body x) (s := after)
      (by simpa only [executed] using ordinary x after)
    exact ⟨fun taken => noME_a64_bti_at x s ready off direct ⟨checked.1, checked.2.1⟩
      ((takenBtiEdge_iff after).1 taken),
      fun btt => noSError_a64_bti_at x s ready off btt direct (fun _ => ⟨checked.2.2, checked.2.1⟩)⟩
  | true =>
    have raw : decode s = .error (.User (.Error_Undefined ())) after := by
      have thrown : (sailThrow (.Error_Undefined ()) : SailM Unit) after =
          .error (.User (.Error_Undefined ())) after := rfl
      have rejectedRun : decode s = (sailThrow (.Error_Undefined ()) : SailM Unit) after := by
        simpa only [rejected, ↓reduceIte] using execution
      exact rejectedRun.trans thrown
    have noSee : NoSee (decode s) := by rw [raw]; rfl
    have result : (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s =
        .error (.User (.Error_Undefined ())) after :=
      (decodeExecute_eq_of_noSee (encode x) s off noSee).trans raw
    have checked := scalarOutcome_of_ok_or_undefined ⟨after, Or.inr result⟩
    exact ⟨fun _ => checked.1, fun _ => checked.2.2⟩

private theorem logicalImmediate_returns (op : LogicalOp) (flags : Bool)
    (x : Forms.MaskImmediate.Fields)
    (s : State) : ∃ t, ((Forms.LogicalImm.execSpec op flags).prog x).run s = .ok () t ∨
      ((Forms.LogicalImm.execSpec op flags).prog x).run s = .error (.User (.Error_Undefined ())) t
          :=
        by
  simp only [Forms.LogicalImm.execSpec, Forms.LogicalImm.execProg]
  split
  · exact ⟨_, Or.inr rfl⟩
  split
  · exact ⟨_, Or.inr rfl⟩
  · exact ⟨_, Or.inl rfl⟩

private theorem bitfield_returns (extend inzero : Bool) (x : Forms.MaskImmediate.Fields)
    (s : State) : ∃ t, ((Forms.Bitfield.execSpec extend inzero).prog x).run s = .ok () t ∨
      ((Forms.Bitfield.execSpec extend inzero).prog x).run s = .error (.User (.Error_Undefined ()))
          t :=
        by
  simp only [Forms.Bitfield.execSpec, Forms.Bitfield.execProg]
  split
  · exact ⟨_, Or.inr rfl⟩
  split
  · exact ⟨_, Or.inr rfl⟩
  · exact ⟨_, Or.inl rfl⟩

theorem andImm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalImm.And.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3944, 3945, 3946]
      {s with regs := Register.SEE.set Forms.LogicalImm.And.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.And.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.And.encode x) : SailM Unit) s) :=
  guarded_scalar_a64_of_bti_program Forms.LogicalImm.And.decode_eq
      (Forms.LogicalImm.exec_eq .LogicalOp_AND false)
    (logicalImmediate_returns .LogicalOp_AND false) x s ready off

theorem andImm_noME_noFault {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields)
    (s : State)
    (ready : UserReady Forms.LogicalImm.And.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.And.encode x)) s :=
  (andImm_decodeOutcomes x s ready off).1
    (takenBtiEdge_after_of_noFault Forms.LogicalImm.And.form [3944, 3945, 3946] s noFault)

theorem bfm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields)
    (s : State)
    (ready : UserReady Forms.Bitfield.Bfm.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3977, 3978, 3979, 3980]
      {s with regs := Register.SEE.set Forms.Bitfield.Bfm.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Bfm.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Bfm.encode x) : SailM Unit) s) :=
  guarded_scalar_a64_of_bti_program Forms.Bitfield.Bfm.decode_eq
      (Forms.Bitfield.exec_eq false false)
    (bitfield_returns false false) x s ready off

theorem bfm_noME_noFault {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.Bitfield.Bfm.form s) (off : Debug.Off s) (noFault : btiFault s = false)
        :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Bfm.encode x)) s :=
  (bfm_decodeOutcomes x s ready off).1
    (takenBtiEdge_after_of_noFault Forms.Bitfield.Bfm.form [3977, 3978, 3979, 3980] s noFault)

theorem ubfm_decodeOutcomes {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields)
    (s : State)
    (ready : UserReady Forms.Bitfield.Ubfm.form s) (off : Debug.Off s) :
    (TakenBtiEdge (BtiStep.bumpsState [3985, 3986, 3987, 3988]
      {s with regs := Register.SEE.set Forms.Bitfield.Ubfm.form.seeIndex s.regs}) → NoME (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Ubfm.encode x) : SailM Unit) s) ∧
    (BttNotReset s.regs → AvoidsSErrorAt
     (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Ubfm.encode x) : SailM Unit) s) :=
  guarded_scalar_a64_of_bti_program Forms.Bitfield.Ubfm.decode_eq
      (Forms.Bitfield.exec_eq false true)
    (bitfield_returns false true) x s ready off

theorem ubfm_noME_noFault {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.Bitfield.Ubfm.form s) (off : Debug.Off s)
        (noFault : btiFault s = false) :
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Ubfm.encode x)) s :=
  (ubfm_decodeOutcomes x s ready off).1
    (takenBtiEdge_after_of_noFault Forms.Bitfield.Ubfm.form [3985, 3986, 3987, 3988] s noFault)

end IsaWitness.Std.UserView.Decode
end
