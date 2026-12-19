/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Release.Instruction.Translation.Scope357
set_option autoImplicit false

def special : List Form :=
  [.ldaxp_aarch64_instrs_memory_exclusive_pair, .ldxp_aarch64_instrs_memory_exclusive_pair,
   .mrs_aarch64_instrs_system_register_system, .msr_reg_aarch64_instrs_system_register_system,
   .msr_imm_aarch64_instrs_system_register_cpsr, .sys_aarch64_instrs_system_sysops,
   .sysl_aarch64_instrs_system_sysops, .sysp_aarch64_instrs_system_sysops_128]

def ordinary : CallKind → Bool
  | .sys | .sysInstr128 | .defect _ => false
  | _ => true

end IsaWitness.Release.Instruction.Translation.Scope357
