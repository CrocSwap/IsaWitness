/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureFaultForm
public import IsaWitness.Std.Forms.SimdStructure.Witness
public import IsaWitness.Std.Forms.SimdStructure.MultiplePostDecode
public import IsaWitness.Std.Forms.SimdStructure.MultipleRestForms
import all IsaWitness.Std.Forms.SimdStructure.Binding
import all IsaWitness.Std.Forms.SimdStructure.Binding.Defs
import all IsaWitness.Std.Forms.SimdStructure.AdditionalBinding
import all IsaWitness.Std.Forms.SimdStructure.AdditionalBinding.Defs
import all IsaWitness.Std.Forms.SimdStructure.MultipleRestBinding
import all IsaWitness.Std.Forms.SimdStructure.Decode.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructure.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructurePost.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Forms.SimdStructure
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem StructureOrder.multiLoad (rt rn : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (s : Option StructureShape) :
    StructureOrder (match s with
      | none => []
      | some shape => multipleTargets (memorySize q size) shape (target rt) 0 shape.repeats)
      (multipleProg true rt rn size q s) := by
  cases s with
  | none => exact access AccessExit.undefined
  | some sh =>
    exact structureBase [4362, 4363, 4364] rn (rn.toNat != 31)
      (k := fun a base => structureTransfers (memorySize q size) sh true base a (target rt) 0#64
        (structureExitProg rn none base)) fun a base =>
      loop (LaneRun.multipleTransfers _ _ base a _ rn none)

theorem StructureOrder.multiPost (sz : StructureSize) (shape : StructureShape) (rn rm : BitVec 5)
    (rt : Fin 32) : StructureOrder (multipleTargets sz shape rt 0 shape.repeats)
      (structurePostProg sz shape rn rm rt) := by
  unfold structurePostProg
  exact structureBase _ _ _ fun a base => loop (LaneRun.multipleTransfers _ _ base a _ rn (some rm))

private theorem censusLd1 : StructureFaultForm Ld1.witness := by
  refine StructureOrder.cases Ld1.exec Ld1.encode Ld1.form.seeIndex [7] ?_
  intro v
  change StructureOrder (structureTargets (Ld1.encode v)) (Ld1.program v)
  have mult : (Ld1.encode v).getLsbD 24 = false := by
    simp only [Ld1.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have op : (Ld1.encode v).extractLsb' 12 4 = v.opHigh +++ 1#1 +++ v.opLow := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Ld1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, mult, Bool.false_eq_true, ite_false, op, Ld1.field_rt,
    Ld1.field_size, Ld1.field_q]
  exact StructureOrder.multiLoad _ _ _ _ (Ld1.operands v)

private theorem censusLd1MultiplePost : StructureFaultForm Ld1MultiplePost.witness := by
  refine StructureOrder.cases Ld1MultiplePost.exec Ld1MultiplePost.encode Ld1MultiplePost.form.seeIndex [] ?_
  intro v
  change StructureOrder (structureTargets (Ld1MultiplePost.encode v)) (Ld1MultiplePost.program v)
  have mult : (Ld1MultiplePost.encode v).getLsbD 24 = false := by
    simp only [Ld1MultiplePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have op : (Ld1MultiplePost.encode v).extractLsb' 12 4 = v.opHigh +++ 1#1 +++ v.opLow := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Ld1MultiplePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, mult, Bool.false_eq_true, ite_false, op, Ld1MultiplePost.field_rt,
    Ld1MultiplePost.field_size, Ld1MultiplePost.field_q]
  unfold Ld1MultiplePost.program Ld1MultiplePost.operands Ld1MultiplePost.opcode
  cases multipleFormat (v.opHigh +++ 1#1 +++ v.opLow) v.size v.q
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.multiPost _ _ _ _ _

private theorem censusLd2 : StructureFaultForm Ld2.witness := by
  refine StructureOrder.cases Ld2.exec Ld2.encode Ld2.form.seeIndex [7] ?_
  intro v
  change StructureOrder (structureTargets (Ld2.encode v)) (Ld2.program v)
  have mult : (Ld2.encode v).getLsbD 24 = false := by
    simp only [Ld2.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have op : (Ld2.encode v).extractLsb' 12 4 = 8#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Ld2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, mult, Bool.false_eq_true, ite_false, op, Ld2.field_rt,
    Ld2.field_size, Ld2.field_q]
  exact StructureOrder.multiLoad _ _ _ _ (Ld2.operands v)

private theorem censusLd2MultiplePost : StructureFaultForm Ld2MultiplePost.witness := by
  refine StructureOrder.cases Ld2MultiplePost.exec Ld2MultiplePost.encode Ld2MultiplePost.form.seeIndex [] ?_
  intro v
  change StructureOrder (structureTargets (Ld2MultiplePost.encode v)) (Ld2MultiplePost.program v)
  have mult : (Ld2MultiplePost.encode v).getLsbD 24 = false := by
    simp only [Ld2MultiplePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have op : (Ld2MultiplePost.encode v).extractLsb' 12 4 = 8#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Ld2MultiplePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, mult, Bool.false_eq_true, ite_false, op, Ld2MultiplePost.field_rt,
    Ld2MultiplePost.field_size, Ld2MultiplePost.field_q]
  unfold Ld2MultiplePost.program Ld2MultiplePost.operands
  cases multipleFormat (8#4) v.size v.q
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.multiPost _ _ _ _ _

private theorem censusLd3 : StructureFaultForm Ld3.witness := by
  refine StructureOrder.cases Ld3.exec Ld3.encode Ld3.form.seeIndex [7] ?_
  intro v
  change StructureOrder (structureTargets (Ld3.encode v)) (Ld3.program v)
  have mult : (Ld3.encode v).getLsbD 24 = false := by
    simp only [Ld3.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have op : (Ld3.encode v).extractLsb' 12 4 = 4#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Ld3.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, mult, Bool.false_eq_true, ite_false, op, Ld3.field_rt,
    Ld3.field_size, Ld3.field_q]
  exact StructureOrder.multiLoad _ _ _ _ (Ld3.operands v)

private theorem censusLd3MultiplePost : StructureFaultForm Ld3MultiplePost.witness := by
  refine StructureOrder.cases Ld3MultiplePost.exec Ld3MultiplePost.encode Ld3MultiplePost.form.seeIndex [] ?_
  intro v
  change StructureOrder (structureTargets (Ld3MultiplePost.encode v)) (Ld3MultiplePost.program v)
  have mult : (Ld3MultiplePost.encode v).getLsbD 24 = false := by
    simp only [Ld3MultiplePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have op : (Ld3MultiplePost.encode v).extractLsb' 12 4 = 4#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Ld3MultiplePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, mult, Bool.false_eq_true, ite_false, op, Ld3MultiplePost.field_rt,
    Ld3MultiplePost.field_size, Ld3MultiplePost.field_q]
  unfold Ld3MultiplePost.program Ld3MultiplePost.operands
  cases multipleFormat (4#4) v.size v.q
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.multiPost _ _ _ _ _

private theorem censusLd4 : StructureFaultForm Ld4.witness := by
  refine StructureOrder.cases Ld4.exec Ld4.encode Ld4.form.seeIndex [7] ?_
  intro v
  change StructureOrder (structureTargets (Ld4.encode v)) (Ld4.program v)
  have mult : (Ld4.encode v).getLsbD 24 = false := by
    simp only [Ld4.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have op : (Ld4.encode v).extractLsb' 12 4 = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Ld4.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, mult, Bool.false_eq_true, ite_false, op, Ld4.field_rt,
    Ld4.field_size, Ld4.field_q]
  exact StructureOrder.multiLoad _ _ _ _ (Ld4.operands v)

private theorem censusLd4MultiplePost : StructureFaultForm Ld4MultiplePost.witness := by
  refine StructureOrder.cases Ld4MultiplePost.exec Ld4MultiplePost.encode Ld4MultiplePost.form.seeIndex [] ?_
  intro v
  change StructureOrder (structureTargets (Ld4MultiplePost.encode v)) (Ld4MultiplePost.program v)
  have mult : (Ld4MultiplePost.encode v).getLsbD 24 = false := by
    simp only [Ld4MultiplePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have op : (Ld4MultiplePost.encode v).extractLsb' 12 4 = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Ld4MultiplePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, mult, Bool.false_eq_true, ite_false, op, Ld4MultiplePost.field_rt,
    Ld4MultiplePost.field_size, Ld4MultiplePost.field_q]
  unfold Ld4MultiplePost.program Ld4MultiplePost.operands
  cases multipleFormat (0#4) v.size v.q
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.multiPost _ _ _ _ _

@[expose] noncomputable def formsStructureMultiples : List Form :=
  [Ld1.form,
   Ld1MultiplePost.form,
   Ld2.form,
   Ld2MultiplePost.form,
   Ld3.form,
   Ld3MultiplePost.form,
   Ld4.form,
   Ld4MultiplePost.form]

theorem checkedStructureMultiples : CheckedStructure formsStructureMultiples := by
  refine CheckedStructure.cons Ld1.witness rfl censusLd1 ?_
  refine CheckedStructure.cons Ld1MultiplePost.witness rfl censusLd1MultiplePost ?_
  refine CheckedStructure.cons Ld2.witness rfl censusLd2 ?_
  refine CheckedStructure.cons Ld2MultiplePost.witness rfl censusLd2MultiplePost ?_
  refine CheckedStructure.cons Ld3.witness rfl censusLd3 ?_
  refine CheckedStructure.cons Ld3MultiplePost.witness rfl censusLd3MultiplePost ?_
  refine CheckedStructure.cons Ld4.witness rfl censusLd4 ?_
  refine CheckedStructure.cons Ld4MultiplePost.witness rfl censusLd4MultiplePost ?_
  exact CheckedStructure.nil

end
end IsaWitness.Std.Cycle.Proof
