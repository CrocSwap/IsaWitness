/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Census
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.Cssc_Abs
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.Branch_BTI
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.System_Hint
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.System_PaciaHint

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open Sail ArmFull IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open scoped Classical
/-- Local proof for every enabled key. No claim of total decoder coverage. -/
theorem pilotFactsFour : Census (put (put (put (put (put (fun _ => none : Snapshot FormWitness Unit)
      Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» (.excluded ()))
      Forms.Cssc.Abs.form (.enabled Forms.Cssc.Abs.witness))
      Forms.Branch.BTI.form (.enabled Forms.Branch.BTI.witness))
      Forms.System.Hint.form (.enabled Forms.System.Hint.witness))
      Forms.System.PaciaHint.form (.enabled Forms.System.PaciaHint.witness)) (ClassFacts (⟨fun _ w => Function.Injective w.spec.encode, fun _ w => CensusFpOK w,
      fun _ w => w.spec.Step, fun _ w => PartTakenCensusOK2 PartTakenQ w,
      fun _ w => ∀ c ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe,
      fun _ w => EncProgs w⟩ : Policy FormWitness)) := by
  have h0 : Census (fun _ => none : Snapshot FormWitness Unit) (ClassFacts (⟨fun _ w => Function.Injective w.spec.encode, fun _ w => CensusFpOK w,
      fun _ w => w.spec.Step, fun _ w => PartTakenCensusOK2 PartTakenQ w,
      fun _ w => ∀ c ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe,
      fun _ w => EncProgs w⟩ : Policy FormWitness)) := by
    intro k p hp
    cases hp
  have h1 := h0.exclude Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» ()
  have h2 := h1.register _ _ pilot_Cssc_Abs
  have h3 := h2.register _ _ pilot_Branch_BTI
  have h4 := h3.register _ _ pilot_System_Hint
  have h5 := h4.register _ _ pilot_System_PaciaHint
  exact h5

theorem pilotCensusFour : PartTakenInventoryCensus2 PartTakenQ (lookup (put (put (put (put (put (fun _ => none : Snapshot FormWitness Unit)
      Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» (.excluded ()))
      Forms.Cssc.Abs.form (.enabled Forms.Cssc.Abs.witness))
      Forms.Branch.BTI.form (.enabled Forms.Branch.BTI.witness))
      Forms.System.Hint.form (.enabled Forms.System.Hint.witness))
      Forms.System.PaciaHint.form (.enabled Forms.System.PaciaHint.witness))) :=
  inventory_census2 pilotFactsFour

theorem pilotEncFour : ∀ f (w : FormWitness f), lookup (put (put (put (put (put (fun _ => none : Snapshot FormWitness Unit)
      Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» (.excluded ()))
      Forms.Cssc.Abs.form (.enabled Forms.Cssc.Abs.witness))
      Forms.Branch.BTI.form (.enabled Forms.Branch.BTI.witness))
      Forms.System.Hint.form (.enabled Forms.System.Hint.witness))
      Forms.System.PaciaHint.form (.enabled Forms.System.PaciaHint.witness)) f = some w → EncProgs w :=
  inventory_encProgs pilotFactsFour

theorem pilotDrawsFour : ∀ f (w : FormWitness f), lookup (put (put (put (put (put (fun _ => none : Snapshot FormWitness Unit)
      Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» (.excluded ()))
      Forms.Cssc.Abs.form (.enabled Forms.Cssc.Abs.witness))
      Forms.Branch.BTI.form (.enabled Forms.Branch.BTI.witness))
      Forms.System.Hint.form (.enabled Forms.System.Hint.witness))
      Forms.System.PaciaHint.form (.enabled Forms.System.PaciaHint.witness)) f = some w →
    ∀ c ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe :=
  inventory_draws pilotFactsFour

end
end IsaWitness.Std.RegistryV2
