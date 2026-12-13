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
#btt_gen ArmFull.Functions.decode_fcmp_float_aarch64_instrs_float_compare_uncond
#btt_gen ArmFull.Functions.decode_fcmpe_float_aarch64_instrs_float_compare_uncond
#btt_gen ArmFull.Functions.decode_fccmp_float_aarch64_instrs_float_compare_cond
#btt_gen ArmFull.Functions.decode_fcvtzs_float_int_aarch64_instrs_float_convert_int
#btt_gen ArmFull.Functions.decode_fcvtzu_float_int_aarch64_instrs_float_convert_int
#btt_gen ArmFull.Functions.decode_fcvt_float_aarch64_instrs_float_convert_fp
#btt_gen ArmFull.Functions.decode_scvtf_float_int_aarch64_instrs_float_convert_int
#btt_gen ArmFull.Functions.decode_ucvtf_float_int_aarch64_instrs_float_convert_int
#btt_gen ArmFull.Functions.decode_fmov_float_gen_aarch64_instrs_float_convert_int
end IsaWitness.Std.UserView.Btt
end
