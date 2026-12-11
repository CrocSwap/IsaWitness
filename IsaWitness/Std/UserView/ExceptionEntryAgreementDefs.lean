/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Agreement.Internal.RegimeAgreement
public import IsaWitness.Std.UserView.ExceptionDebugAgreementDefs
public import IsaWitness.Std.UserView.ExceptionBrbeAgreementDefs
public import IsaWitness.Std.UserView.ExceptionSErrorAgreementDefs
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemAccessAgreement
public import IsaWitness.Std.Model.LocFrame.Copy
import IsaWitness.Std.Model.Agree
import IsaWitness.Std.Model.SimdAccess

namespace IsaWitness.Std.UserView.ExceptionEntryAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

section

end

@[expose] public def reads : List Loc :=
  (ExceptionDebugAgreement.enableReads ++ ExceptionBrbeAgreement.enableReads) ++ ExceptionSErrorAgreement.enableReads

end
end IsaWitness.Std.UserView.ExceptionEntryAgreement
