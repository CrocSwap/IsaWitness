/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ExclusiveCensus
public import IsaWitness.Release.Export.L6ExclPairExit
public import IsaWitness.Release.Export.L6WideCensus
public import IsaWitness.Release.Export.L6StructureExact
public import IsaWitness.Release.Export.L6StructureCase
public import IsaWitness.Release.Export.L6HintCensus
import IsaWitness.ModelIface.Step.Export.L6PacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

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

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.L6.L5A
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.L6SystemCases IsaWitness.Release.L6.L5A
open IsaWitness.Release.Export.L6Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Release.Export.L6FaultOrderProfile

theorem otherCheckedExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (sys : d.form ∉ residualOther) (str : d.form ∉ formsStructureLoads) :
    CaseExit s w d.form (cs.prog real d.fields) x r := by
  by_cases known : d.form ∈ knownForms
  · exact knownExit start reach form known
  have H := l1CycleStart357S_toS3HypFullG start
  rcases remaining_cases (H.invCanon _ _ d.inInv) known with
    h | h | memory | atomic | excl | pair | branch
  · exact (sys h).elim
  · exact (str h).elim
  · rcases memorySplit memory with table | rest
    · exact exactToCase (memoryExit start reach form table)
    rcases reducedSplit _ rest with pac | cnt | rem
    · exact exactToCase (pacExit start reach form pac)
    · exact exactToCase (checkedPrewrite start reach form
        (List.mem_append_right _ (List.mem_singleton.mpr cnt)))
    simp only [reducedMemory, List.mem_append] at rem
    rcases rem with (lane | store) | wide
    · exact exactToCase (laneExact start reach form lane)
    · exact exactToCase (storesExact start reach form store)
    · exact exactToCase (wideExit start reach form wide)
  · exact exactToCase (atomicExit start reach form atomic)
  · exact exactToCase (exclusiveExit start reach form (List.mem_of_mem_drop excl))
  · exact exactToCase (exclPairExit start reach form pair)
  · exact exactToCase (branchExit start reach form branch)

theorem structureOtherExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (sys : d.form ∉ residualOther) :
    CaseExit s w d.form (cs.prog real d.fields) x r := by
  by_cases str : d.form ∈ formsStructureLoads
  · exact structureCase start reach form str
  exact otherCheckedExit start reach form sys str

end IsaWitness.Release.Export.L6Faults
