/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.StructureStoreProps

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `StructureStoreExit` — store form membership & exit combinators -/

open IsaWitness.Std

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

theorem formsStructureStores_length : formsStructureStores.length = 16 := rfl

theorem mem_formsStructureStores_st1Mult :
    Form.st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb ∈ formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st1MultPost :
    Form.st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc ∈
      formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st2Mult :
    Form.st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb ∈ formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st2MultPost :
    Form.st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc ∈
      formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st3Mult :
    Form.st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb ∈ formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st3MultPost :
    Form.st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc ∈
      formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st4Mult :
    Form.st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb ∈ formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st4MultPost :
    Form.st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc ∈
      formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st1Lane :
    Form.st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb ∈ formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st1LanePost :
    Form.st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc ∈
      formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st2Lane :
    Form.st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb ∈ formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st2LanePost :
    Form.st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc ∈
      formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st3Lane :
    Form.st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb ∈ formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st3LanePost :
    Form.st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc ∈
      formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st4Lane :
    Form.st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb ∈ formsStructureStores := by
  simp [formsStructureStores]

theorem mem_formsStructureStores_st4LanePost :
    Form.st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc ∈
      formsStructureStores := by
  simp [formsStructureStores]

/-- Route a structure-store form vs non-store form exit obligation cleanly. -/
theorem structureStoreExit_combine {P Q : Prop} {f : Form}
    (hStore : f ∈ formsStructureStores → P)
    (hOther : f ∉ formsStructureStores → Q) : P ∨ Q :=
  if h : f ∈ formsStructureStores then Or.inl (hStore h) else Or.inr (hOther h)

/-- Combine load-structure, store-structure, and remaining forms into a 3-way dispatch. -/
theorem allSimdStructureExit_combine {P Q R : Prop} {f : Form}
    (hLoad : f ∈ Lanes.formsStructureLoads → P)
    (hStore : f ∈ formsStructureStores → Q)
    (hOther : f ∉ Lanes.formsStructureLoads → f ∉ formsStructureStores → R) :
    P ∨ Q ∨ R :=
  if hl : f ∈ Lanes.formsStructureLoads then Or.inl (hLoad hl)
  else if hs : f ∈ formsStructureStores then Or.inr (Or.inl (hStore hs))
  else Or.inr (Or.inr (hOther hl hs))

end IsaWitness.Cycle.Proof.User.Faults
