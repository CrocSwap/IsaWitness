/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureLaneFault
public import IsaWitness.Std.Forms.SimdStructure.Witness
public import IsaWitness.Std.Forms.SimdStructure.MultipleRestForms
import all IsaWitness.Std.Forms.SimdStructure.Decode.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructure.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLoop.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructurePostStore.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFP
import all IsaWitness.Std.Kit.LoadStore.Sequence
import all IsaWitness.Std.Kit.LoadStore.PairOverlap.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.DirectErrorCall
import all IsaWitness.Std.Base.Schema.Defs

open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Forms.SimdStructure
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace FaultOrder

theorem storeTransfers (sz : StructureSize) (shape : StructureShape) (addr : BitVec 64)
    (a : AccessDescriptor) (rt : Fin 32) (off : BitVec 64) {k : BitVec 64 → Prog}
    (h : ∀ v, FaultOrder (k v)) : FaultOrder (structureTransfers sz shape false addr a rt off k) := by
  unfold structureTransfers RangeTransfer.program
  refine rangeSteps _ _ _ _ _ ?_ h
  intro r pos rest hr
  unfold structureElements RangeTransfer.program
  refine rangeSteps _ _ _ _ _ ?_ hr
  intro e p next hn
  unfold structureRegisters RangeTransfer.program
  refine rangeSteps _ _ _ _ _ ?_ (fun _ => hn _)
  intro _ cursor cont hc
  exact laneWrite _ _ _ _ _ (hc _)

theorem storeMultiple (rt rn : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) : FaultOrder (multipleProg false rt rn size q shape) := by
  cases shape
  · exact fail
  · exact structurePrefix [4362, 4363, 4364] false rn (rn.toNat != 31)
      (k := fun a addr => structureTransfers (memorySize q size) _ false addr a (target rt) 0#64
        (fun _ => speSIMDFPTail)) fun _ _ =>
        storeTransfers _ _ _ _ _ _ fun _ => closed.test write done

theorem storeMultiplePost (sz : StructureSize) (shape : StructureShape) (rn rm : BitVec 5)
    (rt : Fin 32) : FaultOrder (structurePostStoreProg sz shape rn rm rt) := by
  unfold structurePostStoreProg
  exact structurePrefix _ _ _ _ fun _ _ =>
    storeTransfers _ _ _ _ _ _ fun _ => (structEnd _ _ _ _).1

end FaultOrder

private theorem censusSt1 : CensusFaultForm St1.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St1.exec St1.form.seeIndex [7] ?_⟩
  exact fun _ => FaultOrder.storeMultiple _ _ _ _ _

private theorem censusSt2 : CensusFaultForm St2.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St2.exec St2.form.seeIndex [7] ?_⟩
  exact fun _ => FaultOrder.storeMultiple _ _ _ _ _

private theorem censusSt3 : CensusFaultForm St3.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St3.exec St3.form.seeIndex [7] ?_⟩
  exact fun _ => FaultOrder.storeMultiple _ _ _ _ _

private theorem censusSt4 : CensusFaultForm St4.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St4.exec St4.form.seeIndex [7] ?_⟩
  exact fun _ => FaultOrder.storeMultiple _ _ _ _ _

private theorem censusSt1MultiplePost : CensusFaultForm St1MultiplePost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St1MultiplePost.exec St1MultiplePost.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (St1MultiplePost.program v)
  unfold St1MultiplePost.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.storeMultiplePost _ _ _ _ _

private theorem censusSt2MultiplePost : CensusFaultForm St2MultiplePost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St2MultiplePost.exec St2MultiplePost.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (St2MultiplePost.program v)
  unfold St2MultiplePost.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.storeMultiplePost _ _ _ _ _

private theorem censusSt3MultiplePost : CensusFaultForm St3MultiplePost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St3MultiplePost.exec St3MultiplePost.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (St3MultiplePost.program v)
  unfold St3MultiplePost.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.storeMultiplePost _ _ _ _ _

private theorem censusSt4MultiplePost : CensusFaultForm St4MultiplePost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St4MultiplePost.exec St4MultiplePost.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (St4MultiplePost.program v)
  unfold St4MultiplePost.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.storeMultiplePost _ _ _ _ _

@[expose] noncomputable def formsStructureStores : List Form :=
  [St1.form,
   St2.form,
   St3.form,
   St4.form,
   St1MultiplePost.form,
   St2MultiplePost.form,
   St3MultiplePost.form,
   St4MultiplePost.form]

theorem checkedStructureStores : CheckedCensus formsStructureStores := by
  refine CheckedCensus.cons St1.witness rfl censusSt1 ?_
  refine CheckedCensus.cons St2.witness rfl censusSt2 ?_
  refine CheckedCensus.cons St3.witness rfl censusSt3 ?_
  refine CheckedCensus.cons St4.witness rfl censusSt4 ?_
  refine CheckedCensus.cons St1MultiplePost.witness rfl censusSt1MultiplePost ?_
  refine CheckedCensus.cons St2MultiplePost.witness rfl censusSt2MultiplePost ?_
  refine CheckedCensus.cons St3MultiplePost.witness rfl censusSt3MultiplePost ?_
  refine CheckedCensus.cons St4MultiplePost.witness rfl censusSt4MultiplePost ?_
  exact CheckedCensus.nil

end
end IsaWitness.Std.Cycle.Proof
