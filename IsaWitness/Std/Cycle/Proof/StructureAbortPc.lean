/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureAbortEC
public import IsaWitness.Std.Cycle.Proof.StructureEntryCase
public import IsaWitness.Std.Cycle.Proof.ReadErrorCalls
import all IsaWitness.Std.Cycle.Proof.ReadErrorBase
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.Proof.S3MemPremises

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section


theorem structureAbortPc {r s t : State} (h : ExecW r s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hp : MemReadPremise s va n acc)
    {e : Sail.Error exception} (err : Mem_read va n acc s = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧ ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
    (projRegs t).pc = (projRegs s).pc := by
  obtain ⟨ee, ec⟩ := structureAbortEC h hp err
  refine ⟨ee, ec, ?_⟩
  rcases readFrame_of_premise h hp with ⟨_, _, ok, _⟩ | ⟨_, bad, _, same⟩
  · cases err.symm.trans ok
  · cases err.symm.trans bad
    rw [same]

theorem StructureEntry.abortPc {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} (h : StructureEntry real inv s t) :
    (projRegs t).pc = (projRegs s).pc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, agree⟩ := h.prefix
  rw [← agree.1]

theorem StructureEntry.abortElr {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} (h : StructureEntry real inv s t)
    (el : s.regs.PSTATE.EL = 0#2) (nz : t.regs.PSTATE.EL ≠ 0#2) :
    elrAt t.regs = s.regs._PC := by
  simpa [projRegs, el, nz] using h.abortPc

end
end IsaWitness.Std.Cycle.Proof
