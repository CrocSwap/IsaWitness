/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Census
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.AddSubCarry_Sbcs
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.Branch_BTI
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.Cssc_Abs
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.System_Hint
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.System_PaciaHint

namespace IsaWitness.Std.RegistryV2
open Sail ArmFull IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open scoped Classical
set_option autoImplicit false
public section

/-- Generated local census only. Selection and retry are separate obligations. -/
theorem pilotInventory : PartTakenInventoryCensus2 PartTakenQ (lookup (put (put (put (put (put (put (fun _ => none : Snapshot FormWitness Unit)
      Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» (.excluded ()))
      Form.«bti_aarch64_instrs_system_hints» (.enabled Forms.Branch.BTI.witness))
      Form.«hint_aarch64_instrs_system_hints» (.enabled Forms.System.Hint.witness))
      Form.«pacia_aarch64_instrs_integer_pac_pacia_hint» (.enabled Forms.System.PaciaHint.witness))
      Form.«abs_aarch64_instrs_integer_arithmetic_unary_abs» (.enabled Forms.Cssc.Abs.witness))
      Form.«sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry» (.enabled Forms.AddSubCarry.Sbcs.witness))) := by
  have h0 : Census (fun _ => none : Snapshot FormWitness Unit)
      (ClassFacts (⟨fun _ w => Function.Injective w.spec.encode, fun _ w => CensusFpOK w,
        fun _ w => w.spec.Step, fun _ w => PartTakenCensusOK2 PartTakenQ w,
        fun _ w => ∀ c ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe,
        fun _ w => EncProgs w⟩ : Policy FormWitness)) := by
    intro k p hp
    cases hp
  have h1 := h0.exclude Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» ()
  have h2 := h1.register Form.«bti_aarch64_instrs_system_hints» Forms.Branch.BTI.witness pilot_Branch_BTI
  have h3 := h2.register Form.«hint_aarch64_instrs_system_hints» Forms.System.Hint.witness pilot_System_Hint
  have h4 := h3.register Form.«pacia_aarch64_instrs_integer_pac_pacia_hint» Forms.System.PaciaHint.witness pilot_System_PaciaHint
  have h5 := h4.register Form.«abs_aarch64_instrs_integer_arithmetic_unary_abs» Forms.Cssc.Abs.witness pilot_Cssc_Abs
  have h6 := h5.register Form.«sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry» Forms.AddSubCarry.Sbcs.witness pilot_AddSubCarry_Sbcs
  exact inventory_census2 h6

end
end IsaWitness.Std.RegistryV2
