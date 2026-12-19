/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.Profile
public import IsaWitness.Cycle.Interface.SeeReset
import IsaWitness.ModelIface.Step.Export.UserMappedPage

public section
namespace IsaWitness.Release.Export.EntryUser
open ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Chip
open IsaWitness.ModelIface.Step.Export.UserMappedPage (start)
set_option autoImplicit false

/-- Debug resources have been initialized to the supplied counts.
The three reset sentinels allowed by a census match are excluded here.
The transaction condition is independent of the current exception level. -/
theorem initialized (s : State) (counts : DebugResources)
    (hb : Register.NUM_BREAKPOINTS.get s.regs = (counts.breakpoints : Int))
    (hw : Register.NUM_WATCHPOINTS.get s.regs = (counts.watchpoints : Int))
    (hc : Register.__num_ctx_breakpoints.get s.regs = (counts.contextAwareBreakpoints : Int))
    (ht : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0) :
    (s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1 ∧ s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1 ∧
      s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) ∧
    (featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0) := by
  have chosen {x : Int} {n : Nat} (h : x = (n : Int)) : x ≠ -1 := by omega
  exact ⟨⟨chosen hb, chosen hw, chosen hc⟩, ht⟩

private noncomputable def sample (n : Int) : State :=
  let r := Register.NUM_WATCHPOINTS.set 3 (Register.__num_ctx_breakpoints.set 1 start.regs)
  { start with regs := Register.NUM_BREAKPOINTS.set n r }

theorem initializedInput : ∃ (s : State) (counts : DebugResources),
    Register.NUM_BREAKPOINTS.get s.regs = (counts.breakpoints : Int) ∧
    Register.NUM_WATCHPOINTS.get s.regs = (counts.watchpoints : Int) ∧
    Register.__num_ctx_breakpoints.get s.regs = (counts.contextAwareBreakpoints : Int) ∧
    (featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0) := by
  refine ⟨seeReset (sample 4), ⟨4,3,1⟩, rfl, rfl, rfl, .inl ?_⟩
  decide +kernel

end IsaWitness.Release.Export.EntryUser
end
