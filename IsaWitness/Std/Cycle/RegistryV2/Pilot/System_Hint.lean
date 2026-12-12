/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.ClassFacts
public import IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
public import IsaWitness.Std.Cycle.Proof.S3CensusEncQ
public import IsaWitness.Std.Cycle.Proof.S3FormInst
public import IsaWitness.Std.Cycle.Proof.S3TakenQ
public import IsaWitness.Std.Cycle.Proof.S3Fp31_0
public import IsaWitness.Std.Cycle.Proof.S3Vts7_0
public import IsaWitness.Std.Cycle.Proof.S3RaisesSee
public import IsaWitness.Std.Cycle.Proof.S3CallsQ3
public import IsaWitness.Std.Cycle.Proof.S3Draws7_0

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open Sail ArmFull IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Concrete V1 assembly leaf. No aggregate slow or heavy premise. -/
theorem pilot_System_Hint : ClassFacts (⟨fun _ w => Function.Injective w.spec.encode, fun _ w => CensusFpOK w,
      fun _ w => w.spec.Step, fun _ w => PartTakenCensusOK2 PartTakenQ w,
      fun _ w => ∀ c ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe,
      fun _ w => EncProgs w⟩ : Policy FormWitness)
    Forms.System.Hint.form Forms.System.Hint.witness := by
  refine ⟨Forms.System.Hint.witness.spec.encode_inj, S3Fp.fp_System_Hint,
    Forms.System.Hint.witness.step, ?_, S3Draws.d_System_Hint, encProgs_of_calls (by decide +kernel)⟩
  refine ⟨S3Fp.fp_System_Hint, ?_, ?_, ?_, ?_⟩
  · intro real _ _ cs hc fields
    exact S3Vts.t_System_Hint cs hc real fields
  · intro real _ _ cs hc fields
    have h := S3Raises.r_System_Hint cs hc real fields
    rw [allowedKinds_eq] at h
    exact h
  · intro real _ _ cs hc fields
    exact S3CallsQ.qx_System_Hint cs hc real fields
  · first | decide +kernel | (intro k hk hc; exfalso; revert k hc; decide +kernel)

end
end IsaWitness.Std.RegistryV2
