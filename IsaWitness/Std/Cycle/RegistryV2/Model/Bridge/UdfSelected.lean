/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Udf
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Selected
public import IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.OutcomeDefs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std.Cycle
namespace Bridge

/-- At an arbitrary retry floor, selecting UDF pins both the source rank
and the complete latched action. -/
theorem udf_selected (real : Type) [SailReal real] (w : BitVec 32)
    (s : SequentialState Regs oracleChoiceSource) (pc : Int)
    (hit : classifyFormAbove (Register.SEE.get s.regs) w =
      some .udf_perm_undef_aarch64_instrs_udf) :
    choose real w (Register.SEE.get s.regs) (select w) = some (1017, reservedAction w) ∧
    ArmFull.Functions.__DecodeA64 (real := real) pc w s = reservedAction w s := by
  have h := List.find?_some hit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have chosen := udf real w _ h.2 h.1
  refine ⟨chosen, ?_⟩
  rw [selected, chosen]
  rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
