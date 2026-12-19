/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureExitCondition
public import IsaWitness.Cycle.Proof.User.Lanes.StructureOrderDefs
public import IsaWitness.Cycle.Interface.UserRoutes

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureOrderECDefs` — EC=0x24 structure exit predicates -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

/-- Every `StructureEntry` yields a `StructureExitEC` witness on the executed case program. -/
theorem StructureEntry.toExitEC {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} (h : StructureEntry real inv s t) :
    ∃ (w : BitVec 32) (r u : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      d.form ∈ formsStructureLoads ∧
      (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
      LaneFault (structureTargets w) (projRegs s) u ∧
      ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 := by
  obtain ⟨_, hec, _, _, _, w, r, u, d, cs, _, _, hmem, hrun, _, _, _, hfault⟩ := h
  exact ⟨w, r, u, d, cs, hmem, hrun, hfault, hec⟩

end IsaWitness.Cycle.Proof.User.Lanes
