/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.LaneRun
public import IsaWitness.Std.Release.Boundary.Defs
public import IsaWitness.Std.Cycle.Proof.ReadPairContinuation
public import IsaWitness.Std.Cycle.Proof.StructureLaneFault
public import IsaWitness.Std.Cycle.Proof.BranchFaultForm

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- Local certificate for the transfer loop, after access and base checks. -/
@[expose] def LaneRunEC (targets : List (Fin 32)) (p : Prog) : Prop :=
  ∀ ⦃W : Footprint⦄ ⦃x : State⦄, GapCtx W x → WriteFpOK W → W.Pairwise Exception.Disj →
    ProgSetsSat (CensusSet W) p → ∀ G, p.CallArgs @ErrorCallQ G → ∀ t, G t.regs →
    ExecInvW W x t → ∀ e u, p.run t = .error e u →
      e = .User (.Error_ExceptionTaken ()) ∧ LaneFault targets (projRegs t) u ∧
      ((Release.Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24

end
end IsaWitness.Std.Cycle.Proof
