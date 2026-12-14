/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Model.EndOfDecode
theorem btc_get (r : Regs) : Register.BTypeCompatible.get r = r.BTypeCompatible := rfl
theorem igp_get (r : Regs) : Register.InGuardedPage.get r = r.bank_Bool .InGuardedPage := rfl
end IsaWitness.ModelIface.Step.Supply.Model.EndOfDecode

namespace IsaWitness.Std
export IsaWitness.ModelIface.Step.Supply.Model.EndOfDecode (btc_get igp_get)
end IsaWitness.Std
