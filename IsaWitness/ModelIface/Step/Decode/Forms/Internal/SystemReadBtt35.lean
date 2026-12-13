/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SystemReadBtt68
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Btt
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS
public section
namespace IsaWitness.Std.UserView.Btt
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

#btt_gen ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg5
#btt_gen ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg4
#btt_gen ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg3
end IsaWitness.Std.UserView.Btt
end
