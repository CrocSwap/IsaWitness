/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ReadPairContinuation
public import IsaWitness.Std.Cycle.Proof.StructureLaneFault
public import IsaWitness.Std.Cycle.Proof.BranchFaultForm

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- Agreement of the user register projections outside the listed SIMD destinations. -/
@[expose] def LaneAgree (visited : List (Fin 32)) (a b : UserRegs) : Prop :=
  {a with vlow := b.vlow} = b ∧ ∀ j, j ∉ visited → a.vlow j = b.vlow j

/-- A fault arose at an actual memory read, before the corresponding register
write. The destinations in the successful prefix may repeat. -/
@[expose] def LaneFault (targets : List (Fin 32)) (a : UserRegs) (u : State) : Prop :=
  ∃ prior i rest, targets = prior ++ i :: rest ∧ LaneAgree prior a (projRegs u) ∧
    CycleEpilogueReady u ∧ ∃ (r : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
      Mem_read va n acc r = .error (.User (.Error_ExceptionTaken ())) u ∧ projRegs u = projRegs r

/-- Local certificate for the transfer loop, after access and base checks. -/
@[expose] def LaneRun (targets : List (Fin 32)) (p : Prog) : Prop :=
  ∀ ⦃W : Footprint⦄ ⦃x : State⦄, GapCtx W x → WriteFpOK W → W.Pairwise Exception.Disj →
    ProgSetsSat (CensusSet W) p → ∀ G, p.CallArgs @ErrorCallQ G → ∀ t, G t.regs →
    ExecInvW W x t → ∀ e u, p.run t = .error e u →
      e = .User (.Error_ExceptionTaken ()) ∧ LaneFault targets (projRegs t) u

end
end IsaWitness.Std.Cycle.Proof
