/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SingleCensus
public import IsaWitness.Release.Export.L6PairCensus
public import IsaWitness.Release.Export.L6SimdPairCensus
import IsaWitness.Cycle.Export.S3
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.L6Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open IsaWitness.Release.L6.L5A IsaWitness.Cycle.Proof.L6.L5A
open IsaWitness.Release.Export.L6Profile

theorem fullRetry (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) :
    WitnessedRetry fullInventory s c acc := by
  haveI := missingSysStep_inst
  haveI := formsOpen
  exact IsaWitness.Export.S3.witnessedRetry fullInventory
    (IsaWitness.Forms.Export.Inventory.canon_total
      (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet)) rfl) s c acc

def memoryTable := singleTable ++ pairTable ++ simdPairs ++ L6SimdSingleFault.extraForms

theorem memoryTable_eq :
    (∀ f ∈ formsGprSingles, f ∈ memoryTable) ∧
    (∀ f ∈ formsSimdSingles, f ∈ memoryTable) ∧
    (∀ f ∈ formsGprPairs, f ∈ memoryTable) ∧
    (∀ f ∈ formsSimdPairs, f ∈ memoryTable) := by decide +kernel

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem memoryExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ memoryTable) : L5C.ExactFormExit (cs.prog real d.fields) x r := by
  simp only [memoryTable, List.mem_append] at h
  rcases h with ((single | pair) | simd) | extra
  · exact singleExit start reach form single
  · exact pairExit start reach form pair
  · exact simdPairExit start reach form simd
  · exact extraExit start reach form extra

def remainingMemory : List Form :=
  formsLiteral ++ formsPacOrder ++ formsStructureLane ++ formsStructureStores ++ formsWide

theorem memorySplit {op : Form} (h : op ∈ formsCensusFamilies) :
    op ∈ memoryTable ∨ op ∈ remainingMemory := by
  simp only [formsCensusFamilies, List.mem_append] at h
  obtain ⟨g, s, gp, sp⟩ := memoryTable_eq
  simp only [remainingMemory, List.mem_append]
  grind only

theorem fullCycle (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    ((EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∨
      ∃ f x dr w r, ∃ (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
        ReachExec s f x dr w ∧ ExecForm real fullInventory w x r d cs ∧
        d.form ∉ knownForms ∧ d.form ∉ memoryTable ∧
        (d.form ∈ residualOther ∨ d.form ∈ formsStructureLoads ∨ d.form ∈ remainingMemory ∨
          d.form ∈ formsAtomic ∨ d.form ∈ formsExclusive.drop 6 ∨ d.form ∈ formsExclPair ∨
          d.form ∈ formsBranch) ∧ ¬ CaseExit s w d.form (cs.prog real d.fields) x r) ∧
      EntryHostPC s t := by
  obtain ⟨result, host⟩ := cycleCensus start cfg (fullRetry s c acc) hc nz
  refine ⟨result.imp_right ?_, host⟩
  rintro ⟨a, b, draw, word, v, dec, branch, reach, form, outside, rest, bad⟩
  have noMem := fun h => bad (exactToCase (memoryExit start reach form h))
  refine ⟨a, b, draw, word, v, dec, branch, reach, form, outside, noMem, ?_, bad⟩
  exact rest.imp_right fun h => h.imp_right fun k =>
    k.imp_left fun m => (memorySplit m).resolve_left noMem

end IsaWitness.Release.Export.L6Faults
