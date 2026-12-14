/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.VectorLengthAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionLengthAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel agree_mono')
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

private theorem implicitIesbExact (s : State) :
    ImpDefBool "Has Implicit Error Synchronization Barrier before Exception" s = .ok false s := by
  unfold ImpDefBool
  simp (config := {decide := true}) only [↓reduceIte]
  rfl

private theorem iesbInsertExact (el : BitVec 2) (s : State) :
    InsertIESBBeforeException el s = .ok false s := by
  unfold InsertIESBBeforeException HaveIESB __IMPDEF_boolean
  simp only [bind, EStateM.bind, feature_run, sail_ite_apply, pure_apply]
  cases hf : featureAt s.regs .FEAT_IESB <;>
      simp only [hf, Bool.false_eq_true, ite_false, ite_true, implicitIesbExact]

theorem implicitIesb_agreement {V : List Loc} (el : BitVec 2) :
    ActionAgreement V SameNonRegs (InsertIESBBeforeException el) := by
  intro s t ha hm
  rw [iesbInsertExact, iesbInsertExact]
  exact ⟨rfl, ha, hm⟩

theorem streamingLength {V : List Loc} (mem : ∀ l ∈ lengthReads, l ∈ V) :
    ActionAgreement V SameNonRegs (CurrentSVL_read ()) :=
  currentSvl_agreement mem

theorem maxStreamingLength {V : List Loc}
    (mem : Loc.bInt .«__max_implemented_smeveclen» ∈ V) :
    ActionAgreement V SameNonRegs (MaxImplementedSVL ()) := by
  exact (agreeClosed V).readReg Register.__max_implemented_smeveclen
    (fun a b h => @congrArg Regs Int ((Loc.bInt .«__max_implemented_smeveclen»).copy a b)
      b Register.__max_implemented_smeveclen.get (h _ mem))

theorem maxSvl_in_reads : Loc.bInt .«__max_implemented_smeveclen» ∈ lengthReads :=
  maxSvlLoc_in_lengthReads

theorem ieSync {V : List Loc} (el : BitVec 2) :
    ActionAgreement V SameNonRegs (InsertIESBBeforeException el) := implicitIesb_agreement el

end
end IsaWitness.Std.UserView.ExceptionLengthAgreement
