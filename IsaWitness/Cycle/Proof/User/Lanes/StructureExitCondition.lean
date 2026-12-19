/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.LaneAgreement
public import IsaWitness.Cycle.Interface.Boundary

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open ArmFull IsaWitness.Std.Release
namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

/-- An EC=0x24 structure exit either exits with exact register preservation (`EntryOffsetFP`)
or aborts at a `LaneFault` on `ts` with `ESR.EC = 0x24`. -/
def StructureExitEC (ts : List (Fin 32)) (p : Prog) (s : State) : Prop :=
  (∀ t, p.run s = .error (.User (.Error_ExceptionTaken ())) t →
    projRegs t = projRegs s) ∨
  ∃ u, p.run s = .error (.User (.Error_ExceptionTaken ())) u ∧
    LaneFault ts (projRegs s) u ∧ ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24

end IsaWitness.Cycle.Proof.User.Lanes
