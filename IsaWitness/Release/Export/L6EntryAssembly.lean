/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6EntryFlagsCycle
public import IsaWitness.Release.Export.L6SystemOtherExit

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


open IsaWitness.Cycle.Proof.L6.L5A
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.L6SysCensusRest
open IsaWitness.Release.Export.L6SystemCases IsaWitness.Release.L6.L5A
theorem entryAssembly (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    (EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∧ EntryHostPC s t := by
  apply classCycle start cfg (fullRetry s c acc) hc nz
  intro a b draw word v dec branch reach form args
  by_cases sys : dec.form ∈ residualOther
  · exact systemOtherExit start cfg reach form sys
  exact structureOtherExit start reach form sys

theorem otherCycleRegs (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (other : Boundary.cycleSvcWord s = none) :
    projRegs t = projRegs s ∨
      (fpTrapExit t ∧ ProjRegsFP (projRegs s) (projRegs t)) ∨
      StructureEntry real fullInventory s t := by
  rcases (entryAssembly start cfg hc nz).1 with (⟨k, hk, eq, svc⟩ | fp) | str
  · rcases hk with rfl | rfl
    · exact .inl (by simpa using eq)
    exact ((svc rfl).2 other).elim
  · exact .inr (.inl fp.2)
  exact .inr (.inr str)

theorem entryCycle387 (start : L1CycleStartPremises357S fullInventory fullInventory s c acc)
    (cfg : CfgScope s) (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) :
    (EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∧ EntryHostPC s t ∧
    ((projRegs t).fpStatus ≠ (projRegs s).fpStatus →
      Boundary.cycleSvcWord s = none ∧ fpTrapExit t ∧
      {projRegs t with fpStatus := (projRegs s).fpStatus} = projRegs s ∧
      ∃ mask : BitVec 64, mask ≠ 0#64 ∧ mask &&& ~~~0x9F#64 = 0#64 ∧
        (projRegs t).fpStatus = (projRegs s).fpStatus ||| mask) := by
  obtain ⟨h, pc⟩ := entryAssembly start cfg hc nz
  exact ⟨h, pc, entryStatusChanged h⟩

end IsaWitness.Release.Export.L6Faults
