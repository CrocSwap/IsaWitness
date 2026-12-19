/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureOrderECDefs

@[expose] public noncomputable section

/-! # L5A (`M3`): `StructureExitCombinators` — `StructureOtherExit` & `AllStructureExit` -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

/-- Generic `StructureOtherExit` combinator: splits on `f ∈ formsStructureLoads`. -/
theorem structureOtherExit_combine {P Q : Prop} {f : Form}
    (hStruct : f ∈ formsStructureLoads → P ∨ Q)
    (hOther : f ∉ formsStructureLoads → P) :
    P ∨ (f ∈ formsStructureLoads ∧ Q) := by
  by_cases h : f ∈ formsStructureLoads
  · exact Or.imp_right (fun q => ⟨h, q⟩) (hStruct h)
  · exact .inl (hOther h)

/-- Generic `AllStructureExit` combinator: splits residual system forms from structure/other. -/
theorem allStructureExit_combine {P Q : Prop} {f : Form} {sysForms : List Form}
    (hSys : f ∈ sysForms → P)
    (hRest : f ∉ sysForms → P ∨ (f ∈ formsStructureLoads ∧ Q)) :
    P ∨ (f ∈ formsStructureLoads ∧ Q) := by
  by_cases h : f ∈ sysForms
  · exact .inl (hSys h)
  · exact hRest h

theorem mem_formsStructureLoads_ld1Lane :
    Form.ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb ∈ formsStructureLoads := by
  decide

theorem mem_formsStructureLoads_ld1LanePost :
    Form.ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc ∈ formsStructureLoads := by
  decide

theorem mem_formsStructureLoads_ld2Lane :
    Form.ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb ∈ formsStructureLoads := by
  decide

theorem mem_formsStructureLoads_ld3Lane :
    Form.ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb ∈ formsStructureLoads := by
  decide

theorem mem_formsStructureLoads_ld4Lane :
    Form.ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb ∈ formsStructureLoads := by
  decide

theorem formsStructureLoads_length : formsStructureLoads.length = 24 := by
  decide

end IsaWitness.Cycle.Proof.User.Lanes
