/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Ascending
public import IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle
namespace Bind

private theorem lower {lo : Int} {fs : List Form} {f : Form}
    (h : ascending lo fs = true) (hf : f ∈ fs) : lo < f.seeIndex := by
  induction fs generalizing lo with
  | nil => cases hf
  | cons g gs ih =>
    rw [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hf with eq | mem
    · subst g; exact h.1
    · exact Int.lt_trans h.1 (ih h.2 mem)

private theorem selfMatch (f : Form) : matchesForm f f.witness = true := by
  exact Form.witness_ok f

theorem prefix_selected {lo : Int} {fs : List Form} {f : Form}
    (h : ascending lo fs = true) (hf : f ∈ fs) (tail : List Form) :
    (fs ++ tail).find? (fun g => decide (f.seeIndex - 1 < g.seeIndex) &&
        matchesForm g f.witness) = some f := by
  induction fs generalizing lo with
  | nil => cases hf
  | cons g gs ih =>
    rw [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.cons_append, List.find?_cons]
    rcases List.mem_cons.mp hf with eq | mem
    · subst g
      have lt : f.seeIndex - 1 < f.seeIndex := by omega
      simp [selfMatch, lt]
    · have lt := lower h.2 mem
      have hn : ¬ (f.seeIndex - 1 < g.seeIndex) := by omega
      simp [hn, ih h.2 mem]

end Bind

end
end IsaWitness.Std.RegistryV2
