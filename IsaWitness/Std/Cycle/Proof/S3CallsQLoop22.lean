module
public import IsaWitness.Std.Cycle.Proof.S3CallArgsLoopTac
public import IsaWitness.Std.Cycle.Proof.S3CallsQLSKit
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
public import IsaWitness.Std.Forms.SimdStructure.Witness
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
namespace IsaWitness.Std.Cycle.Proof.S3CallsQ
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

private theorem c_SimdStructure_Ld4ReplicatePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld4ReplicatePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs ExcArgsOK (fun _ => True) := by
  ca_cases_loop

public section

/-- `CensusSlow.q_SimdStructure_Ld4ReplicatePost` (decision 239): the census proof, with the structure loop closed under the descriptor-input
invariant (`S3CallArgsLoopTac`), lifted along `callArgs_partTakenQ`. -/
theorem qx_SimdStructure_Ld4ReplicatePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld4ReplicatePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs PartTakenQ (fun _ => True) :=
  fun c hc real _ x => callArgs_partTakenQ (c_SimdStructure_Ld4ReplicatePost c hc real x)

end
end IsaWitness.Std.Cycle.Proof.S3CallsQ
