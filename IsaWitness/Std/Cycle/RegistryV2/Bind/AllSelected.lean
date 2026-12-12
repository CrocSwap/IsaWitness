/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Membership
public import IsaWitness.Std.Cycle.RegistryV2.Bind.SelectionCheck
public import IsaWitness.Std.Cycle.RegistryV2.Bind.AscendingProof
import all IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle
namespace Bind
set_option maxRecDepth 10000

private theorem last_check : ((allForms.drop 767).drop 2).all selected = true := by
  decide +kernel

private theorem tail_check : (allForms.drop 767).all selected = true := by
  have h := List.take_append_drop 2 (allForms.drop 767)
  exact h ▸ (show (((allForms.drop 767).take 2) ++ ((allForms.drop 767).drop 2)).all selected = true by
    rw [List.all_append, tail_sample, last_check]; rfl)

private theorem selected_sound {f : Form} (h : selected f = true) :
    classifyFormAbove (f.seeIndex - 1) f.witness = some f := by
  unfold selected at h
  have eq := beq_iff_eq.mp h
  cases hs : classifyFormAbove (f.seeIndex - 1) f.witness with
  | none => rw [hs] at eq; cases eq
  | some g =>
    rw [hs] at eq
    have same : g.ctorIdx = f.ctorIdx := Option.some.inj eq
    rw [← Form.ofNat_ctorIdx g, same, Form.ofNat_ctorIdx]

/-- A classifier query for every legacy form. This is an existence result
over all query floors, not a claim about reachable execution states. -/
theorem all_selected (f : Form) :
    classifyFormAbove (f.seeIndex - 1) f.witness = some f := by
  have mem := mem_domain f
  rw [← List.take_append_drop 767 allForms] at mem
  rcases List.mem_append.mp mem with front | back
  · have h := prefix_selected prefix_check front (allForms.drop 767)
    rw [List.take_append_drop] at h
    exact h
  · exact selected_sound (List.all_eq_true.mp tail_check f back)

end Bind

end
end IsaWitness.Std.RegistryV2
