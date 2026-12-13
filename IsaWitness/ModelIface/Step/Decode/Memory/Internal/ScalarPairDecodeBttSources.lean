/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BoundDecodeBtt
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
#btt_gen ArmFull.Functions.decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx
#btt_gen ArmFull.Functions.decode_ldp_gen_aarch64_instrs_memory_pair_general_pre_idx
#btt_gen ArmFull.Functions.decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx
#btt_gen ArmFull.Functions.decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx
#btt_gen ArmFull.Functions.decode_ldpsw_aarch64_instrs_memory_pair_general_offset
end IsaWitness.Std.UserView.Btt
end
