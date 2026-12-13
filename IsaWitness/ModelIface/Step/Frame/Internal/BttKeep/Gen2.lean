/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Frame.Internal.BttKeep.Gen1

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option Elab.async false
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.UserView.Btt
set_option autoImplicit false
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.CS (fin)

-- slice 2 of the immediate branch's call order (split for the 60 s module limit)
#prop_gen_slice ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate
    IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto 560 1120 by btt_free

end IsaWitness.Std.UserView.Btt
