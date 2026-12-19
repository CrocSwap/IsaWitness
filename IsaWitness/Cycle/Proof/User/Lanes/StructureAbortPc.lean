/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryCore

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureAbortPc` — PC and ELR preservation at abort (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

theorem StructureEntry.abortPc {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} (h : StructureEntry real inv s t) :
    (projRegs t).pc = (projRegs s).pc :=
  (h.scalarRegs).1

theorem StructureEntry.abortElr {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} (h : StructureEntry real inv s t)
    (el : s.regs.PSTATE.EL = 0#2) (nz : t.regs.PSTATE.EL ≠ 0#2) :
    elrAt t.regs = s.regs._PC := by
  simpa [projRegs, el, nz] using h.abortPc

end IsaWitness.Cycle.Proof.User.Lanes
