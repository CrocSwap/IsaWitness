/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ExclAccessCall
public import IsaWitness.Std.Cycle.Proof.CensusFaultForm
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- Branch bookkeeping and link writes may be followed by profiling. Such
suffixes return under execution readiness and the inventory write census. -/
@[expose] def BranchTail (p : Prog) : Prop :=
  ∀ ⦃W : Footprint⦄ ⦃x t : State⦄, ProgSetsSat (CensusSet W) p → ExecW x t →
    ∃ u, p.run t = .ok () u

/-- Before the first projected write, all potentially faulting calls retain
the strong execution invariant on success. -/
@[expose] def BranchOrder (p : Prog) : Prop :=
  ∀ ⦃W : Footprint⦄ ⦃x : State⦄ ⦃ks : List CallKind⦄, W.Pairwise Exception.Disj →
    ErrorCalls W ks x @PartTakenTerm → p.Calls ks → ProgSetsSat (CensusSet W) p → AccessExit W x p

@[expose] def BranchFaultForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ w.effects.calls, k ∉ [CallKind.sys, .userSys, .sysInstr128,
    .timedWait, .callSupervisor, .checkSupervisorTrap]) ∧
  CallKind.takeException ∉ w.effects.calls ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, BranchOrder (cs.prog real x)

@[expose] def CheckedBranch (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → BranchFaultForm w

end
end IsaWitness.Std.Cycle.Proof
