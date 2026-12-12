/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Compile
public import IsaWitness.Std.Cycle.RegistryV2.Model.First
public import IsaWitness.Std.Cycle.RegistryV2.Model.Resume

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull

theorem first_correct {α : Type} (miss : SailM α) (cs : List (Site α))
    (s : SequentialState Regs oracleChoiceSource) :
    compileSites miss cs s = resumeSite miss (firstSite (Register.SEE.get s.regs) cs) s := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [compileSites, firstSite, List.find?_cons]
    cases hp : c.pattern <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]
    · exact ih
    · change (if Register.SEE.get s.regs <b c.rank then resumeSite miss (some c)
                else compileSites miss cs) s = _
      cases (Register.SEE.get s.regs <b c.rank)
      · exact ih
      · rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
