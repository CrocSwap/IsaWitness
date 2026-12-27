/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.SystemStatic
public import IsaWitness.Release.Export.MemoryCensus
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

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

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes
open IsaWitness.Release.Export.Profile

def knownForms : List Form := staticForms ++ vectorForms ++ orderedExclusive ++ systemStatic

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem exactToCase {p : Prog} {op : Form} (h : Syndrome.ExactFormExit p x r) :
    CaseExit s w op p x r := by
  intro u
  refine ⟨(h u).1, fun run hel => ?_⟩
  obtain ⟨ready, eq⟩ := (h u).2 run hel
  exact ⟨ready, .inl eq⟩

def Remaining (op : Form) : Prop :=
  op ∈ residualOther ∨ op ∈ formsStructureLoads ∨ op ∈ formsCensusFamilies ∨
  op ∈ formsAtomic ∨ op ∈ formsExclusive.drop 6 ∨ op ∈ formsExclPair ∨ op ∈ formsBranch

theorem remaining_cases {op : Form} {wit : FormWitness op}
    (canon : fullInventory op = some wit) (outside : op ∉ knownForms) : Remaining op := by
  by_cases sys : op ∈ residualOther
  · exact .inl sys
  by_cases st : op ∈ formsStructureLoads
  · exact .inr (.inl st)
  have h := other_forms canon sys st
  simp only [knownForms, staticForms, vectorForms, orderedExclusive,
    List.mem_append, not_or] at outside
  simp only [formsProfileFamilies, List.mem_append] at h
  have part : op ∈ formsExclusive → op ∈ formsExclusive.drop 6 := by
    intro mem
    have m := List.mem_append.mp (show op ∈ formsExclusive.take 6 ++ formsExclusive.drop 6 by
      rw [List.take_append_drop]; exact mem)
    exact m.resolve_left outside.1.2.2
  unfold Remaining
  grind only

end IsaWitness.Release.Export.Faults
