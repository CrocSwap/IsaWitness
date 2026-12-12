/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SimdPairFaultOrder
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureForms
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureRest
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureForms.Defs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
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

theorem structurePrefix (sites : List Nat) (ld : Bool) (rn : BitVec 5) (tag : Bool)
    {k : AccessDescriptor → BitVec 64 → Prog} (h : ∀ a b, FaultOrder (k a b)) :
    FaultOrder (structureBaseProg sites ld rn tag k) :=
  adv (closed.bumps _ (choice fun _ => skip (peek fun a => base rn (h a))))

theorem structEnd (rn : BitVec 5) (post : Option (BitVec 5)) (addr stride : BitVec 64) :
    FaultOrder (structureExitProg rn post addr stride) ∧
    (structureExitProg rn post addr stride).Calls [] ∧ (structureExitProg rn post addr stride).Raises [] := by
  cases post with
  | none => exact ⟨closed.test write done, simdTail⟩
  | some rm =>
    have wb (v : BitVec 64) : FaultOrder (writeBaseProg rn v) ∧
        (writeBaseProg rn v).Calls [] ∧ (writeBaseProg rn v).Raises [] := by
      unfold writeBaseProg
      split <;> exact ⟨write, .setRegs .done, .setRegs .done⟩
    have hp : FaultOrder (postProg rn rm addr stride) ∧
        (postProg rn rm addr stride).Calls [] ∧ (postProg rn rm addr stride).Raises [] := by
      unfold postProg
      split
      · exact wb _
      · exact ⟨peek fun _ => (wb _).1, .peek fun _ => (wb _).2.1, .peek fun _ => (wb _).2.2⟩
    exact ⟨closed.test (afterWrite hp.2) hp.1, .test (.setRegs hp.2.1) hp.2.1,
      .test (.setRegs hp.2.2) hp.2.2⟩

theorem laneRead (sz : StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) {k : Prog} (h : k.Calls [] ∧ k.Raises []) :
    FaultOrder (loadStructureLane sz e rt addr acc k) :=
  peek fun _ => call (fun _ h => h) (fun _ => trivial) fun _ => (writeThen _ _ h).1

theorem laneWrite (sz : StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) {k : Prog} (h : FaultOrder k) :
    FaultOrder (storeStructureLane sz e rt addr acc k) :=
  peek fun _ => call (fun _ h => h) (fun _ => trivial) fun _ => h

theorem laneSingle (ld : Bool) (f : SingleStructureFormat ld) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) : FaultOrder (singleStructureProg ld f rn post rt) := by
  unfold singleStructureProg
  apply structurePrefix
  intro a addr
  cases f with
  | lane w i =>
    cases ld
    · exact laneWrite _ _ _ _ _ (structEnd _ _ _ _).1
    · exact laneRead _ _ _ _ _ (structEnd _ _ _ _).2
  | replicate sz =>
    exact call (fun _ h => h) (fun _ => trivial) fun _ => (writeThen _ _ (structEnd _ _ _ _).2).1

theorem laneOneLoad (f : SingleStructureFormat true) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) : FaultOrder (singleStructureNProg 1 true f rn post rt) := by
  unfold singleStructureNProg
  apply structurePrefix
  intro a addr
  cases f with
  | lane w i => exact laneRead _ _ _ _ _ (structEnd _ _ _ _).2
  | replicate sz =>
    exact call (fun _ h => h) (fun _ => trivial) fun _ => (writeThen _ _ (structEnd _ _ _ _).2).1

theorem rangeSteps {α : Type} (i n : Nat) (step : Nat → α → (α → Prog) → Prog)
    (s : α) (k : α → Prog)
    (h : ∀ j a next, (∀ v, FaultOrder (next v)) → FaultOrder (step j a next))
    (hk : ∀ v, FaultOrder (k v)) : FaultOrder (RangeTransfer.programFrom i n step s k) := by
  induction n generalizing i s with
  | zero => exact hk s
  | succ n ih => exact h i s _ fun v => ih (i+1) v

theorem laneStoreN (n : Nat) (f : SingleStructureFormat false) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) : FaultOrder (singleStructureNProg n false f rn post rt) := by
  unfold singleStructureNProg
  apply structurePrefix
  intro a addr
  cases f with
  | lane w i =>
    refine rangeSteps 0 n (laneStepProg w false i.val addr a) (0#64, rt)
      (fun st => structureExitProg rn post addr st.1) ?_ (fun _ => (structEnd _ _ _ _).1)
    intro j st next h
    exact laneWrite _ _ _ _ _ (h _)

end FaultOrder

private theorem censusLd1Lane : CensusFaultForm Ld1Lane.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Ld1Lane.exec Ld1Lane.form.seeIndex [7, 4338] ?_⟩
  intro v
  change FaultOrder (Ld1Lane.program v)
  unfold Ld1Lane.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneSingle _ _ _ _ _

private theorem censusLd1LanePost : CensusFaultForm Ld1LanePost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Ld1LanePost.exec Ld1LanePost.form.seeIndex [4339] ?_⟩
  intro v
  change FaultOrder (Ld1LanePost.program v)
  unfold Ld1LanePost.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneOneLoad _ _ _ _

private theorem censusLd1Replicate : CensusFaultForm Ld1Replicate.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Ld1Replicate.exec Ld1Replicate.form.seeIndex [7, 4340] ?_⟩
  intro v
  change FaultOrder (Ld1Replicate.program v)
  unfold Ld1Replicate.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneOneLoad _ _ _ _

private theorem censusLd1ReplicatePost : CensusFaultForm Ld1ReplicatePost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Ld1ReplicatePost.exec Ld1ReplicatePost.form.seeIndex [4341] ?_⟩
  intro v
  change FaultOrder (Ld1ReplicatePost.program v)
  unfold Ld1ReplicatePost.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneOneLoad _ _ _ _

private theorem censusSt1Lane : CensusFaultForm St1Lane.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St1Lane.exec St1Lane.form.seeIndex [7, 4354] ?_⟩
  intro v
  change FaultOrder (St1Lane.program v)
  unfold St1Lane.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneStoreN _ _ _ _ _

private theorem censusSt1LanePost : CensusFaultForm St1LanePost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St1LanePost.exec St1LanePost.form.seeIndex [4355] ?_⟩
  intro v
  change FaultOrder (St1LanePost.program v)
  unfold St1LanePost.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneSingle _ _ _ _ _

private theorem censusSt2Lane : CensusFaultForm St2Lane.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St2Lane.exec St2Lane.form.seeIndex [7, 4356] ?_⟩
  intro v
  change FaultOrder (St2Lane.program v)
  unfold St2Lane.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneStoreN _ _ _ _ _

private theorem censusSt2LanePost : CensusFaultForm St2LanePost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St2LanePost.exec St2LanePost.form.seeIndex [4357] ?_⟩
  intro v
  change FaultOrder (St2LanePost.program v)
  unfold St2LanePost.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneStoreN _ _ _ _ _

private theorem censusSt3Lane : CensusFaultForm St3Lane.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St3Lane.exec St3Lane.form.seeIndex [7, 4358] ?_⟩
  intro v
  change FaultOrder (St3Lane.program v)
  unfold St3Lane.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneStoreN _ _ _ _ _

private theorem censusSt3LanePost : CensusFaultForm St3LanePost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St3LanePost.exec St3LanePost.form.seeIndex [4359] ?_⟩
  intro v
  change FaultOrder (St3LanePost.program v)
  unfold St3LanePost.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneStoreN _ _ _ _ _

private theorem censusSt4Lane : CensusFaultForm St4Lane.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St4Lane.exec St4Lane.form.seeIndex [7, 4360] ?_⟩
  intro v
  change FaultOrder (St4Lane.program v)
  unfold St4Lane.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneStoreN _ _ _ _ _

private theorem censusSt4LanePost : CensusFaultForm St4LanePost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases St4LanePost.exec St4LanePost.form.seeIndex [4361] ?_⟩
  intro v
  change FaultOrder (St4LanePost.program v)
  unfold St4LanePost.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.laneStoreN _ _ _ _ _

@[expose] noncomputable def formsStructureLane : List Form :=
  [Ld1Lane.form,
   Ld1LanePost.form,
   Ld1Replicate.form,
   Ld1ReplicatePost.form,
   St1Lane.form,
   St1LanePost.form,
   St2Lane.form,
   St2LanePost.form,
   St3Lane.form,
   St3LanePost.form,
   St4Lane.form,
   St4LanePost.form]

theorem checkedStructureLane : CheckedCensus formsStructureLane := by
  refine CheckedCensus.cons Ld1Lane.witness rfl censusLd1Lane ?_
  refine CheckedCensus.cons Ld1LanePost.witness rfl censusLd1LanePost ?_
  refine CheckedCensus.cons Ld1Replicate.witness rfl censusLd1Replicate ?_
  refine CheckedCensus.cons Ld1ReplicatePost.witness rfl censusLd1ReplicatePost ?_
  refine CheckedCensus.cons St1Lane.witness rfl censusSt1Lane ?_
  refine CheckedCensus.cons St1LanePost.witness rfl censusSt1LanePost ?_
  refine CheckedCensus.cons St2Lane.witness rfl censusSt2Lane ?_
  refine CheckedCensus.cons St2LanePost.witness rfl censusSt2LanePost ?_
  refine CheckedCensus.cons St3Lane.witness rfl censusSt3Lane ?_
  refine CheckedCensus.cons St3LanePost.witness rfl censusSt3LanePost ?_
  refine CheckedCensus.cons St4Lane.witness rfl censusSt4Lane ?_
  refine CheckedCensus.cons St4LanePost.witness rfl censusSt4LanePost ?_
  exact CheckedCensus.nil

end
end IsaWitness.Std.Cycle.Proof
