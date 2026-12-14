/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BtiNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Transfer the outcome classification through an exact model-result equation. -/
theorem outcomes_of_eq {α : Type} {a b : SailM α} {s t : State}
    (same : a s = b t) (checked : NoME b t ∧ NoSee (b t)) :
    NoME a s ∧ NoSee (a s) :=
  ⟨noME_iff.2 (fun e u h => noME_iff.1 checked.1 e u (same.symm.trans h)),
    by rw [same]; exact checked.2⟩

theorem decodeProgram_noME {real : Type} [SailReal real] (word : BitVec 32) (s : State)
    (off : Debug.Off s) (p : Prog) (t : State)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s = p.run t)
    (checked : NoME p.run t ∧ NoSee (p.run t)) :
    NoME (__DecodeExecute (real := real) .__A64 word) s := by
  have noSee : NoSee (__DecodeA64 (real := real) s.regs._PC.toNat word s) := by rw [dispatch]; exact
      checked.2
  have actual := (decodeExecute_eq_of_noSee word s off noSee).trans dispatch
  exact noME_iff.2 fun err final h => noME_iff.1 checked.1 err final (actual.symm.trans h)

theorem eodProgram_noME (bti : Bool) (p : Prog) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (taken : TakenBtiEdge s)
    (ordinary : bti = false ∨ btiFault s = false → NoME p.run s ∧ NoSee (p.run s)) :
    NoME (EodCases.eodW bti p).run s ∧ NoSee ((EodCases.eodW bti p).run s) := by
  cases bti
  · exact ordinary (.inl rfl)
  · cases fault : btiFault s
    · have result : (EodCases.eodW true p).run s = p.run s := by
        simp only [EodCases.eodW, ↓reduceIte, Prog.run_test, fault, Bool.false_eq_true]
      have checked := ordinary (.inr fault)
      exact ⟨noME_iff.2 (fun err t h => noME_iff.1 checked.1 err t (result.symm.trans h)),
        by rw [result]; exact checked.2⟩
    · obtain ⟨error, finish, out, notSee⟩ := (takenBtiEdge_iff s).1 taken hb fault
      have exactOutcome : (EodCases.eodW true p).run s = .error (.User error) finish := by
        simp only [EodCases.eodW, ↓reduceIte, Prog.run_test, fault, EodCases.bteCall,
          Prog.run_call, Call.run, Exc.run, out]
      refine ⟨noME_iff.2 ?_, by rw [exactOutcome]; exact notSee⟩
      intro e t h
      rw [exactOutcome] at h
      cases h
      exact ⟨_, rfl⟩

theorem sailBind_noME_noSee {α β : Type} (a : SailM α) (k : α → SailM β) (s : State)
    (first : NoME a s ∧ NoSee (a s))
    (rest : ∀ v t, a s = .ok v t → NoME (k v) t ∧ NoSee (k v t)) :
    NoME (EStateM.bind a k) s ∧ NoSee (EStateM.bind a k s) := by
  refine ⟨noME_bind first.1 (fun v t h => (rest v t h).1), ?_⟩
  cases h : a s with
  | ok v t =>
    rw [EStateM.bind, h]
    exact (rest v t h).2
  | error e t =>
    have result : EStateM.bind a k s = .error e t := by simp only [EStateM.bind, h]
    have classified := first.2
    rw [h] at classified
    rw [result]
    cases e <;> exact classified

end IsaWitness.Std.UserView.Decode
end
