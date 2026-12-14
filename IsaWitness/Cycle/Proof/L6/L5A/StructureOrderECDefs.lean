/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5A.StructureOrderDefs
public import IsaWitness.Cycle.Interface.L6Routes

@[expose] public noncomputable section

/-! # L6 Lane L5A (`M3`): `StructureOrderECDefs` — EC=0x24 structure exit predicates -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.L6.L5A
set_option autoImplicit false

/-- An EC=0x24 structure exit either exits with exact register preservation (`EntryOffsetFP`)
or aborts at a `LaneFault` on `ts` with `ESR.EC = 0x24`. -/
def StructureExitEC (ts : List (Fin 32)) (p : Prog) (s : State) : Prop :=
  (∀ t, p.run s = .error (.User (.Error_ExceptionTaken ())) t →
    projRegs t = projRegs s) ∨
  ∃ u, p.run s = .error (.User (.Error_ExceptionTaken ())) u ∧
    LaneFault ts (projRegs s) u ∧ ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24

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

end IsaWitness.Cycle.Proof.L6.L5A
