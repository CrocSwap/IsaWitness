/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SeeReset

/-! This switch controls model table walks. Hardware TLB maintenance is a separate premise. -/
public section
namespace IsaWitness.Cycle.Export.ModelTlbControl
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
set_option autoImplicit false

theorem initialized_iff (s : State) (enabled : Bool) :
    ModelTlbDisabled { s with regs := Register.__tlb_enabled.set enabled s.regs } ↔
      enabled = false := Iff.rfl

/-- Clearing SEE leaves the model translation switch unchanged. -/
theorem atEntry (s : State) :
    ModelTlbDisabled (seeReset s) ↔ Register.__tlb_enabled.get s.regs = false := Iff.rfl

/-- Project the raw control at a later state from register agreement and the initial setting. -/
theorem of_agree {s t : State} {ls : List Loc}
    (agree : Agree ls s.regs t.regs) (mem : Loc.bBool .__tlb_enabled ∈ ls)
    (off : ModelTlbDisabled s) : Register.__tlb_enabled.get t.regs = false := by
  have eq := congrArg Register.__tlb_enabled.get (agree _ mem)
  exact eq.symm.trans off

end IsaWitness.Cycle.Export.ModelTlbControl
