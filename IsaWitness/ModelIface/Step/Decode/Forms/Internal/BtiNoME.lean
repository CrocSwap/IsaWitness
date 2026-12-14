/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.NoME
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run

import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem takenBtiEdge_iff (s : State) : TakenBtiEdge s ↔
    (featureAt s.regs .FEAT_BTI = true → btiFault s = true →
      ∃ e t, AArch64_BranchTargetException (pcBits s) s = .error (.User e) t ∧ IsSEE e = false) :=
  Iff.rfl

/-- Exact branch split for the actual A64 decoder at the registered form and
its post-SEE state. Both verdicts are the result of running the model. -/
theorem decodeA64_bti_outcome_at {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (ready : UserReady form s)
    (dispatch : (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs})) :
    let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
    let actual := __DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x) s
    ((featureAt after.regs .FEAT_BTI = false ∨ btiFault after = false) ∧ actual = body x after) ∨
      (featureAt after.regs .FEAT_BTI = true ∧ btiFault after = true ∧
        actual = EStateM.bind (AArch64_BranchTargetException (pcBits after)) (fun _ => body x)
          after) := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  let decode := __DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x)
  have direct : decode s = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) after :=
    dispatch
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have nrw : after.regs.PSTATE.nRW = 0#1 := by rw [regs]; exact ready.aarch64
  have aa64 : featureAt after.regs .FEAT_AA64EL0 = true := by rw [regs]; exact ready.aa64el0
  change ((_ ∨ _) ∧ decode s = body x after) ∨ _
  cases bti : featureAt after.regs .FEAT_BTI with
  | false => exact Or.inl ⟨Or.inl rfl, by simp only [direct, EStateM.bind, eod_off after bti]⟩
  | true =>
    simp only [EStateM.bind, eod_on_btc after bti nrw aa64, btc_run after bti nrw aa64] at direct
    cases fault : btiFault after with
    | false => exact Or.inl ⟨Or.inr rfl, by simp only [direct, fault, Bool.false_eq_true,
                                                       ↓reduceIte]⟩
    | true =>
      have taken : decode s = EStateM.bind
          (AArch64_BranchTargetException (pcBits after)) (fun _ => body x) after := by
        simp only [direct, EStateM.bind, fault, ↓reduceIte, bteAt_run]
      exact Or.inr ⟨rfl, rfl, taken⟩

/-- Apply the BTI split to the actual decoder equation. The execute contract
is needed only on the path that reaches the ordinary instruction body. -/
theorem noME_a64_bti_at_of_guard {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (dispatch : (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (BtiStep.bumpsState sites { s with regs := Register.SEE.set form.seeIndex s.regs }))
    (ordinary :
      let after := BtiStep.bumpsState sites
        { s with regs := Register.SEE.set form.seeIndex s.regs }
      (featureAt after.regs .FEAT_BTI = false ∨ btiFault after = false) →
      NoME (body x) after ∧ NoSee (body x after))
    (taken :
      let after := BtiStep.bumpsState sites
        { s with regs := Register.SEE.set form.seeIndex s.regs }
      featureAt after.regs .FEAT_BTI = true → btiFault after = true →
      ∃ e t, AArch64_BranchTargetException (pcBits after) after = .error (.User e) t ∧ IsSEE e =
          false) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState sites { s with regs := Register.SEE.set form.seeIndex s.regs }
  let decode := __DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x)
  have checked : NoME decode s ∧ NoSee (decode s) := by
    rcases decodeA64_bti_outcome_at x s ready dispatch with ⟨ordinaryGuard, result⟩
                                                            | ⟨bti, fault, result⟩
    · have actual : decode s = body x after := result
      refine ⟨noME_iff.2 ?_, by rw [actual]; exact (ordinary ordinaryGuard).2⟩
      intro error final failed
      exact noME_iff.1 (ordinary ordinaryGuard).1 error final (actual.symm.trans failed)
    · obtain ⟨e, final, exceptional, noSee⟩ := taken bti fault
      have atTaken : decode s = EStateM.bind
          (AArch64_BranchTargetException (pcBits after)) (fun _ => body x) after := result
      have outcome : decode s = .error (.User e) final := by
        have edge : AArch64_BranchTargetException (pcBits after) after = .error (.User e) final :=
          exceptional
        rw [atTaken]
        simp only [EStateM.bind, edge]
      refine ⟨noME_iff.2 ?_, by rw [outcome]; exact noSee⟩
      intro error state failed
      rw [outcome] at failed
      cases failed
      exact ⟨e, rfl⟩
  have routed := decodeExecute_eq_of_noSee (encode x) s off checked.2
  apply noME_iff.2
  intro error final failed
  exact noME_iff.1 checked.1 error final (routed.symm.trans failed)

/-- Apply the BTI split to the decoder equation at the actual initial state.
This also accepts the equations for forms with a SEE floor. -/
theorem noME_a64_bti_at {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (dispatch : (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (BtiStep.bumpsState sites { s with regs := Register.SEE.set form.seeIndex s.regs }))
    (ordinary :
      let after := BtiStep.bumpsState sites
        { s with regs := Register.SEE.set form.seeIndex s.regs }
      NoME (body x) after ∧ NoSee (body x after))
    (taken :
      let after := BtiStep.bumpsState sites
        { s with regs := Register.SEE.set form.seeIndex s.regs }
      featureAt after.regs .FEAT_BTI = true → btiFault after = true →
      ∃ e t, AArch64_BranchTargetException (pcBits after) after = .error (.User e) t ∧ IsSEE e =
          false) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  noME_a64_bti_at_of_guard x s ready off dispatch (fun _ => ordinary) taken

/-- Proof obligations for the actual BTI split shared by scalar forms. The execute
body and the taken BTI exception are checked at the state after the decode prefix. -/
theorem noME_a64_bti {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex sites)
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (ordinary :
      let after := BtiStep.bumpsState sites
        { s with regs := Register.SEE.set form.seeIndex s.regs }
      NoME (body x) after ∧ NoSee (body x after))
    (taken :
      let after := BtiStep.bumpsState sites
        { s with regs := Register.SEE.set form.seeIndex s.regs }
      featureAt after.regs .FEAT_BTI = true → btiFault after = true →
      ∃ e t, AArch64_BranchTargetException (pcBits after) after = .error (.User e) t ∧ IsSEE e =
          false) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  noME_a64_bti_at x s ready off
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ordinary taken

end IsaWitness.Std.UserView.Decode
end
