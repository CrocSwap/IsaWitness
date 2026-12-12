/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Consumer
public import IsaWitness.Std.Cycle.RegistryV2.Sve.BoundPolicy
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueChecks
import IsaWitness.Std.Cycle.Proof.S3SveFramePred
import IsaWitness.Std.Cycle.Proof.S3SvePolicy
import IsaWitness.Std.Cycle.Proof.Sve.S3Register
import IsaWitness.Std.Cycle.Proof.Sve.S3PredDrop
import IsaWitness.Std.Cycle.Proof.Sve.DropFinalFacts
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteLandLift
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import IsaWitness.Std.Cycle.Proof.S3PartTakenScoped
import IsaWitness.Std.Cycle.Proof.S3CensusDefectScope

public section
namespace IsaWitness.Std.RegistryV2.Sve
open Sail ArmFull IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 14000

theorem ptrueFacts : ClassFacts (localPolicy census draws encProgs) ptrueKey ⟨ptrue, ptrueProgram⟩ := by
  refine leaf ptrueProgram ptrueRegion ptrueEffects ptrueStep ?_ ?_ ?_
  · intro c hc real _ x
    have frame := Cycle.Proof.Sve.ptrue_frame ptrue.seeIndex c hc real x
    have pol := Cycle.Proof.Sve.ptrue_policy ptrue.seeIndex c hc real x
    refine ⟨Cycle.Proof.Sve.ptrue_dropFinal_writes ptrue.seeIndex c hc real x, frame.2.1, frame.2.2, ?_, pol.2.1⟩
    have callsV3 : (c.prog real x).CallArgs @CensusQV3 (fun _ => True) :=
      Prog.CallArgs.monoQD (Q := @PartTakenQ) (P := @CensusQV3) (fun _ _ h _ => partTakenQ_toV3 h)
        (Cycle.Proof.Sve.ptrue_draws_calls ptrue.seeIndex c hc real x).2
    exact Prog.CallArgs.monoQD (Q := fun u call => CensusQV3 u call ∧ EncQ u call)
      (fun _ _ h => censusEncQSve_of_v3 h.1 h.2) (Prog.CallArgs.and callsV3 pol.1)
  · intro c hc real _ x
    exact (Cycle.Proof.Sve.ptrue_draws_calls ptrue.seeIndex c hc real x).1
  · intro c hc real _ x
    exact (Cycle.Proof.Sve.ptrue_policy ptrue.seeIndex c hc real x).2.2

end IsaWitness.Std.RegistryV2.Sve
end
