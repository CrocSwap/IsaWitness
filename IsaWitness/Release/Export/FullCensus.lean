/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.SingleCensus
public import IsaWitness.Release.Export.PairCensus
public import IsaWitness.Release.Export.SimdPairCensus
import IsaWitness.Cycle.Export.S3
@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes IsaWitness.Cycle.Proof.User.Lanes
open IsaWitness.Release.Export.Profile

theorem fullRetry (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) :
    WitnessedRetry fullInventory s c acc := by
  haveI := missingSysStep_inst
  haveI := formsOpen
  exact IsaWitness.Export.S3.witnessedRetry fullInventory
    (IsaWitness.Forms.Export.Inventory.canon_total
      (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet)) rfl) s c acc

def memoryTable := singleTable ++ pairTable ++ simdPairs ++ IsaWitness.Release.Export.SimdSingleFault.extraForms

theorem memoryTable_eq :
    (∀ f ∈ formsGprSingles, f ∈ memoryTable) ∧
    (∀ f ∈ formsSimdSingles, f ∈ memoryTable) ∧
    (∀ f ∈ formsGprPairs, f ∈ memoryTable) ∧
    (∀ f ∈ formsSimdPairs, f ∈ memoryTable) := by decide +kernel

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

def remainingMemory : List Form :=
  formsLiteral ++ formsPacOrder ++ formsStructureLane ++ formsStructureStores ++ formsWide

theorem memorySplit {op : Form} (h : op ∈ formsCensusFamilies) :
    op ∈ memoryTable ∨ op ∈ remainingMemory := by
  simp only [formsCensusFamilies, List.mem_append] at h
  obtain ⟨g, s, gp, sp⟩ := memoryTable_eq
  simp only [remainingMemory, List.mem_append]
  grind only

end IsaWitness.Release.Export.Faults
