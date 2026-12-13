/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarMemoryExecuteBtt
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
#btt_gen ArmFull.Functions.execute_aarch64_instrs_memory_atomicops_cas_single
#btt_gen ArmFull.Functions.execute_aarch64_instrs_memory_atomicops_ld
#btt_gen ArmFull.Functions.execute_aarch64_instrs_memory_atomicops_swp
#btt_gen ArmFull.Functions.execute_aarch64_instrs_memory_exclusive_single
#btt_gen ArmFull.Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb
#btt_gen ArmFull.Functions.execute_aarch64_instrs_memory_vector_single_no_wb
end IsaWitness.Std.UserView.Btt
end
