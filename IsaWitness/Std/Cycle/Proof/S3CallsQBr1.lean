module
public import IsaWitness.Std.Cycle.Proof.S3CallArgsLoopTac
public import IsaWitness.Std.Cycle.Proof.S3CallsQLSKit
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
public import IsaWitness.Std.Forms.Branch.Bundle
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
namespace IsaWitness.Std.Cycle.Proof.S3CallsQ
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

private theorem c_Branch_BCCond : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BCCond.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs ExcArgsOK (fun _ => True) := by
  first | exact fun c hc real _ x => ca_of_calls (by decide +kernel) ((IsaWitness.Std.Forms.Branch.BCCond.witness).effects.calls_ok c hc real x) | (ca_cases_loop; done)

public section

/-- `CensusSlow.q_Branch_BCCond`: the census proof (it now closes well inside the budget), lifted along `callArgs_partTakenQ`. -/
theorem qx_Branch_BCCond : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BCCond.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs PartTakenQ (fun _ => True) :=
  fun c hc real _ x => callArgs_partTakenQ (c_Branch_BCCond c hc real x)

end
end IsaWitness.Std.Cycle.Proof.S3CallsQ
