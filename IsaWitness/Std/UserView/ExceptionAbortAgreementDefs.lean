/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.ExceptionEntryAgreementDefs
public import IsaWitness.Std.UserView.Agreement.Internal.ExceptionAbortSyndromeAgreement
public import IsaWitness.Std.UserView.Projection.Internal.RegisterAgreement
import IsaWitness.Std.Model.Agree

namespace IsaWitness.Std.UserView.ExceptionAbortAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions Fault GPCF
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.UserView.RegisterAgreement
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

@[expose] def reads : List Loc :=
  .field ._PC :: (ExceptionAbortSyndromeAgreement.reads ++ ExceptionEntryAgreement.reads)

end
end IsaWitness.Std.UserView.ExceptionAbortAgreement
