/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6StructureReached
public import IsaWitness.Release.Export.L6SimdStructL5AP4
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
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
open IsaWitness.Release.Export.L6Faults
namespace IsaWitness.Release.L6.L5A
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.L6.L5A IsaWitness.Cycle.Proof.L6.L2
open IsaWitness.Cycle.Proof.L6.L5B (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts


open IsaWitness.Std.SummaryPhase0
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Step.Cycle.Internal.L6Observed
open IsaWitness.Forms.Impl.Forms

theorem changedEntry (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t) {j : Fin 32}
    (change : (projRegs t).vlow j ≠ (projRegs s).vlow j) :
    ∃ word, cycleA64Word s = some word ∧
      ∃ prior i rest, structureTargets word = prior ++ i :: rest ∧
        j ∈ prior ∧ prior ≠ [] ∧ 2 ≤ (structureTargets word).length ∧
        PriorRead (projRegs s) ∧
        ∃ (v z : State) (va : BitVec 64) (n : Nat) (a : AccessDescriptor),
          Mem_read va n a v = .error (.User (.Error_ExceptionTaken ())) z ∧
          SyncEnd z t ∧ projRegs t = projRegs v ∧ (projRegs v).vlow j ≠ (projRegs s).vlow j := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,ok⟩
  · exact (change (by rw [eq])).elim
  obtain ⟨word,seen,pre,i,rest,targets,mem,ne,len,bad⟩ :=
    changed_before_fault (l1CycleStart357S_toS3HypFullG start) entry change
  exact ⟨word,seen,pre,i,rest,targets,mem,ne,len,ok,bad⟩

theorem changedNotProtected (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t)
    (change : (projRegs t).vlow 0 ≠ (projRegs s).vlow 0) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧ ¬ EntryOffsetFP s t := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · exact (change (by rw [eq])).elim
  exact ⟨entry.2.1, fun exactExit => change (noLaneChange24 exactExit entry.2.1)⟩

theorem reachedLd1LanePost (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t)
    (y : SimdStructure.Ld1LanePost.Fields) (obs : cycleA64Word s = some
      (SimdStructure.Ld1LanePost.encode y)) :
    projRegs t = projRegs s := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · exact eq
  · exact structureEntry_ld1LanePost entry (observedWord start) y obs

theorem reachedLd2Lane (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t)
    (y : SimdStructure.Ld2Lane.Fields) (obs : cycleA64Word s = some (SimdStructure.Ld2Lane.encode
      y)) :
    LaneAgree [targetReg y.rt] (projRegs s) (projRegs t) := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · exact LaneAgree.of_eq eq
  · exact structureEntry_ld2Lane entry (observedWord start) y obs

theorem reachedLd3Lane (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t)
    (y : SimdStructure.Ld3Lane.Fields) (obs : cycleA64Word s = some (SimdStructure.Ld3Lane.encode
      y)) :
    LaneAgree [targetReg y.rt, nextVectorReg (targetReg y.rt)] (projRegs s) (projRegs t) := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · exact LaneAgree.of_eq eq
  · exact structureEntry_ld3Lane entry (observedWord start) y obs

theorem reachedLd4Lane (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsStructureLoads) {u : State}
    (run : (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u)
    (nz : u.regs.PSTATE.EL ≠ 0#2) (finish : SyncEnd u t)
    (y : SimdStructure.Ld4Lane.Fields) (obs : cycleA64Word s = some (SimdStructure.Ld4Lane.encode
      y)) :
    LaneAgree [targetReg y.rt, nextVectorReg (targetReg y.rt),
      nextVectorReg (nextVectorReg (targetReg y.rt))] (projRegs s) (projRegs t) := by
  rcases reachedEntry start reach form h run nz finish with eq | ⟨entry,_⟩
  · exact LaneAgree.of_eq eq
  · exact structureEntry_ld4Lane entry (observedWord start) y obs

end IsaWitness.Release.L6.L5A
