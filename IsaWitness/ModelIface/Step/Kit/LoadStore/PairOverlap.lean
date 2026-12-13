/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.LoadStore.PairOverlap.Defs
import IsaWitness.ModelIface.Step.Kit.LoadStore.PairOverlap.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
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
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The C47 selection for a load pair naming the same destination twice, before end of decode. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

theorem pairOverlap_run (overlap : Bool) (m : PairAction → SailM Unit) (k : PairAction → Prog)
    (s : State) (after : ∀ action t, t.regs = s.regs → m action t = (k action).run t) :
    pairOverlapModel overlap m s = (pairOverlap overlap k).run s := by
  cases overlap
  · exact after _ s rfl
  · have ready : (bumpState 1197 s).regs = s.regs := rfl
    simp only [pairOverlap, pairOverlapModel, Bool.true_eq, ↓reduceIte, Prog.run_choose,
               occLabel_run,
      Undef.run, Bind.bind, EStateM.bind, PreSail.undefined_range_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure,
      show (0 : Int) ≤ 2 by decide, ite_true]
    exact after _ (bumpState 1197 s) ready

/-- The model's constraint test accepts each actual decoder outcome from this rank. -/
theorem pairOverlapModel_eq (overlap : Bool) (m : Bool → SailM Unit) (message : String) :
    pairOverlapModel overlap (fun
      | .transfer unknown => do __ArmCertEndOfDecode (); m unknown
      | .undefined => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      | .stop => do __ArmCertEndOfDecode (); EndOfInstruction ()) =
    (do
      let unknown ← ((do
        if overlap then
          let c ← ConstrainUnpredictable .Unpredictable_LDPOVERLAP
          ArmFull.assert
              ((c == .Constraint_UNKNOWN) || ((c == .Constraint_UNDEF) || (c == .Constraint_NOP)))
            message
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do
            __ArmCertEndOfDecode ()
            sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do
            __ArmCertEndOfDecode ()
            EndOfInstruction ()
            pure false
          | _ => pure false
        else pure false) : SailM Bool)
      __ArmCertEndOfDecode ()
      m unknown : SailM Unit) := by
  cases overlap
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, pairOverlapModel]
  · simp only [pairOverlapModel, ConstrainUnpredictable, C47PickLDPOVERLAP,
      Bool.true_eq, ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext _label
    congr 1
    funext rank
    by_cases r0 : (Sail.Int.toNatChecked rank == 0) = true
    · simp only [r0, pairAction, ↓reduceIte, ArmFull.assert, PreSail.assert,
        Bool.or_true, Bool.true_eq, pure_bind, bind_assoc, EndOfInstruction]
      rfl
    · by_cases r1 : (Sail.Int.toNatChecked rank == 1) = true
      · simp only [r0, r1, pairAction, Bool.false_eq_true, ↓reduceIte, ArmFull.assert,
                   PreSail.assert,
          Bool.or_true, Bool.true_eq, pure_bind, bind_assoc]
        rfl
      · simp only [r0, r1, pairAction, Bool.false_eq_true, ↓reduceIte, ArmFull.assert,
                   PreSail.assert,
          Bool.true_or, Bool.true_eq, pure_bind, bind_assoc]
        rfl


end IsaWitness.Std.LdstKit
