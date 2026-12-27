/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.ExclPairExit
public import IsaWitness.Release.Export.ExclusiveCensus
public import IsaWitness.Release.Export.HintCensus
public import IsaWitness.Release.Export.StructureCase
public import IsaWitness.Release.Export.StructureExact
public import IsaWitness.Release.Export.WideCensus
public import IsaWitness.Release.Export.Breakpoint
public import IsaWitness.Release.Export.SupervisorCase
public import IsaWitness.Release.Export.TimedCase

@[expose] public noncomputable section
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

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.SysCensusRest
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes

omit [SailReal.Laws real] in
theorem entryStatus (h : EntryOffsetFP s t ∨ StructureEntry real inv s t) :
    (projRegs t).fpStatus = (projRegs s).fpStatus ∨
      (Boundary.cycleSvcWord s = none ∧ fpTrapExit t ∧ ProjRegsFP (projRegs s) (projRegs t)) := by
  rcases h with (⟨k, _, eq, _⟩ | trap) | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    eq, _, _, _, _, agree, _⟩
  · have status := congrArg UserRegs.fpStatus eq
    exact .inl status
  · exact .inr trap
  · rw [eq]
    exact .inl (congrArg UserRegs.fpStatus agree.1).symm

omit [SailReal.Laws real] in
theorem entryStatusChanged (h : EntryOffsetFP s t ∨ StructureEntry real inv s t)
    (changed : (projRegs t).fpStatus ≠ (projRegs s).fpStatus) :
    Boundary.cycleSvcWord s = none ∧ fpTrapExit t ∧
    {projRegs t with fpStatus := (projRegs s).fpStatus} = projRegs s ∧
    ∃ mask : BitVec 64, mask ≠ 0#64 ∧ mask &&& ~~~0x9F#64 = 0#64 ∧
      (projRegs t).fpStatus = (projRegs s).fpStatus ||| mask := by
  obtain ⟨other, trap, eq, m, sub, flags⟩ := (entryStatus h).resolve_left changed
  refine ⟨other, trap, eq, m, ?_, sub, flags⟩
  intro zero
  exact changed (by simpa [zero] using flags)

end IsaWitness.Release.Export.Faults
