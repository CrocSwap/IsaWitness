/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.ZeroWalkTyped
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.CacheDescQuiet

/-! # D378/A26/D1161: `CacheQuietWalk` — empty V3 trace on DC/IC by-VA walk (Row 155) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Any maintenance-by-VA translation (`DC` or `IC`) whose appended walk events are V3-empty
and non-SVE yields `EventsPrefixZva`, empty `dataVATraceV3`, and `NoSveDataZva`. -/
theorem cache_quiet_walk {x u : State} {va : BitVec 64} {acc : AccessDescriptor}
    {size : Int} {ad : AddressDescriptor}
    (hk : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC)
    (hWalk : AArch64_TranslateAddress va acc true size x = .ok ad u →
      ∃ δ : List Event, u.regs = x.regs ∧ u.events.toList = x.events.toList ++ δ ∧
        dataVATraceV3 δ = [] ∧ ∀ e ∈ δ, sveDataEvent e = false)
    (tr : AArch64_TranslateAddress va acc true size x = .ok ad u) :
    EventsPrefixZva x u ∧ dataVATraceV3 (eventDelta x u) = [] ∧
      NoSveDataZva x u ∧ u.regs = x.regs ∧
      (acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC) := by
  obtain ⟨δ, hregs, happ, hv3, hsve⟩ := hWalk tr
  obtain ⟨hp, hd, hn⟩ := walk_v3_empty_of_append happ hv3 hsve
  exact ⟨hp, hd, hn, hregs, hk⟩

end IsaWitness.Std.Leak
