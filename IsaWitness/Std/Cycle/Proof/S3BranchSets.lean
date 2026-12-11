module
public import IsaWitness.Std.Cycle.Proof.S3ReadySetsAuto
public import IsaWitness.Std.Forms.Branch.Bundle

import all IsaWitness.Std.Cycle.Proof.S3ReadySetsAuto
import all IsaWitness.Std.Cycle.Proof.S3Narrow
/-! S3 (c): every register update of each branch form keeps execution readiness (`ProgSetsSat ReadySet`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3ReadySetsAuto
namespace IsaWitness.Std.Cycle.Proof.S3BranchSets
set_option maxHeartbeats 4000000
public section
theorem rs_BCCond : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BCCond.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_BCond : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BCond.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_BLRA : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BLRA.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_BLR : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BLR.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_BL : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BL.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_BRA : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BRA.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_BR : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BR.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_BTI : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BTI.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_B : ∀ c ∈ (IsaWitness.Std.Forms.Branch.B.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_CBNZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.CBNZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_CBZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.CBZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_DRPS : ∀ c ∈ (IsaWitness.Std.Forms.Branch.DRPS.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_ERETA : ∀ c ∈ (IsaWitness.Std.Forms.Branch.ERETA.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_ERET : ∀ c ∈ (IsaWitness.Std.Forms.Branch.ERET.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_GCSB : ∀ c ∈ (IsaWitness.Std.Forms.Branch.GCSB.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_RETA : ∀ c ∈ (IsaWitness.Std.Forms.Branch.RETA.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_RET : ∀ c ∈ (IsaWitness.Std.Forms.Branch.RET.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_TBNZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.TBNZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases
theorem rs_TBZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.TBZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    ProgSetsSat ReadySet (c.prog real x) := by ready_sets_cases

end
end IsaWitness.Std.Cycle.Proof.S3BranchSets
