/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Consumer
public import IsaWitness.Std.Cycle.RegistryV2.Sve.BoundPolicy
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiChecks
import IsaWitness.Std.Cycle.Proof.S3SveFrameBytes
import IsaWitness.Std.Cycle.Proof.S3SvePolicy
import IsaWitness.Std.Cycle.Proof.S3SveByteCalls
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

theorem ld1bBiFacts : ClassFacts (localPolicy census draws encProgs) ld1bBiKey ⟨ld1bBi, ld1bBiProgram⟩ := by
  refine leaf ld1bBiProgram ld1bBiRegion ld1bBiEffects ld1bBiStep ?_ ?_ ?_
  · intro c hc real _ x
    have frame := (Cycle.Proof.Sve.ld1bBi_frame ld1bBi.seeIndex c hc real x).1
    have pol := Cycle.Proof.Sve.ld1bBi_policy ld1bBi.seeIndex c hc real x
    refine ⟨Prog.dropFinal_writes frame.1, frame.2.1, frame.2.2, ?_, pol.2.1⟩
    have callsV3 : (c.prog real x).CallArgs @CensusQV3 (fun _ => True) :=
      SveBytes.ld1bBiCallArgs ld1bBi.seeIndex c hc real x (fun _ => True)
    exact Prog.CallArgs.monoQD (Q := fun u call => CensusQV3 u call ∧ EncQ u call)
      (fun _ _ h => censusEncQSve_of_v3 h.1 h.2) (Prog.CallArgs.and callsV3 pol.1)
  · intro c hc real _ x
    exact (Cycle.Proof.Sve.ld1bBi_frame ld1bBi.seeIndex c hc real x).2
  · intro c hc real _ x
    exact (Cycle.Proof.Sve.ld1bBi_policy ld1bBi.seeIndex c hc real x).2.2

end IsaWitness.Std.RegistryV2.Sve
end
