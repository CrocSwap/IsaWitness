/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.ExceptionDebugAgreementDefs
public import IsaWitness.ModelIface.Step.ExceptionBrbeAgreementDefs
public import IsaWitness.ModelIface.Step.ExceptionSErrorAgreementDefs
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAccessAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionEntryAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

@[expose] public section

section

end

@[expose] public def reads : List Loc :=
  (ExceptionDebugAgreement.enableReads ++ ExceptionBrbeAgreement.enableReads) ++
      ExceptionSErrorAgreement.enableReads

end
end IsaWitness.Std.UserView.ExceptionEntryAgreement
