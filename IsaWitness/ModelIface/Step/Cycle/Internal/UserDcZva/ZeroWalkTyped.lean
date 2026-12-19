/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroControls

/-! # D369/A26/D1144: `ZeroWalkTyped` — walk-append & non-SVE bridge for `DataMemZero` (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Any walk appending only non-SVE, V3-empty events satisfies the `dataMemZero_V3T` walk
premise over arbitrary states `s`. -/
theorem walk_v3_empty_of_append {s m : State} {δ : List Event}
    (hApp : m.events.toList = s.events.toList ++ δ)
    (hV3 : dataVATraceV3 δ = [])
    (hNoSve : ∀ e ∈ δ, sveDataEvent e = false) :
    EventsPrefixZva s m ∧ dataVATraceV3 (eventDelta s m) = [] ∧ NoSveDataZva s m := by
  have hDelta : eventDelta s m = δ := by
    have hsz : m.events.size = s.events.size + δ.length := by
      have := congrArg List.length hApp; simpa using this
    simp [eventDelta, Array.toList_extract, hApp, hsz]
  refine ⟨EventsPrefixZva.of_append hApp, ?_, ?_⟩
  · rw [hDelta]; exact hV3
  · intro e he; rw [hDelta] at he; exact hNoSve e he

/-- Combine `ZeroControlRegs` with an append-only walk certificate to discharge
`AArch64_DataMemZero` into V3-empty and SVE-free over arbitrary states `s` and `t`. -/
theorem zero_noDataV3_of_walk {s t : State} (hc : ZeroControlRegs s.regs)
    {regval va : BitVec 64} {acc : AccessDescriptor} {size : Int}
    (hk : acc.acctype = .AccessType_DCZero)
    (hAbortNoOk : ∀ va' f u1 u2, AArch64_Abort va' f u1 ≠ .ok () u2)
    (hWalk : ∀ (ad : AddressDescriptor) (m : State),
      AArch64_TranslateAddress va acc true size (bumpState 1677 s) = .ok ad m →
      ∃ δ : List Event, m.regs = s.regs ∧
        m.events.toList = (bumpState 1677 s).events.toList ++ δ ∧
        dataVATraceV3 δ = [] ∧ ∀ e ∈ δ, sveDataEvent e = false)
    (hr : AArch64_DataMemZero regval va acc size s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t := by
  refine zero_noDataV3_of_controls hc hk hAbortNoOk (fun ad m htr => ?_) hr
  obtain ⟨δ, hregs, happ, hv3, hsve⟩ := hWalk ad m htr
  exact ⟨hregs, walk_v3_empty_of_append happ hv3 hsve⟩

end IsaWitness.Std.Leak
