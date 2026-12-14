/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.CacheQuietWalk

/-! # D378/A26/D1161: `CacheAbortQuiet` — faulting cache walk + data abort V3-empty (Row 157) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Composing a quiet cache translation walk (`x -> u`) with a data-abort exception event
(`u -> t`, appending `.takeException (some ad.fault)` and preserving memory) yields an
append-only event log with empty `dataVATraceV3` and `NoSveDataZva`. -/
theorem cache_abort_quiet {x u t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {size : Int} {ad : AddressDescriptor}
    (hk : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC)
    (hWalk : AArch64_TranslateAddress va acc true size x = .ok ad u →
      ∃ δ : List Event, u.regs = x.regs ∧ u.events.toList = x.events.toList ++ δ ∧
        dataVATraceV3 δ = [] ∧ ∀ e ∈ δ, sveDataEvent e = false)
    (tr : AArch64_TranslateAddress va acc true size x = .ok ad u)
    (hAbortLog : t.events = u.events.push (Event.takeException (some ad.fault)))
    (hAbortMem : t.mem = u.mem) :
    (EventsPrefixZva x t ∧ dataVATraceV3 (eventDelta x t) = [] ∧ NoSveDataZva x t) ∧
      t.mem = u.mem ∧ t.events = u.events.push (Event.takeException (some ad.fault)) := by
  obtain ⟨⟨δ, hδ⟩, hv3, hnsve, _, _⟩ := cache_quiet_walk hk hWalk tr
  have hTail : t.events.toList = u.events.toList ++ [Event.takeException (some ad.fault)] := by
    rw [hAbortLog, Array.toList_push]
  have hAll : t.events.toList =
      x.events.toList ++ (δ ++ [Event.takeException (some ad.fault)]) := by
    rw [hTail, hδ, List.append_assoc]
  have hDeltaU : eventDelta x u = δ := by
    have hsz : u.events.size = x.events.size + δ.length := by
      have := congrArg List.length hδ; simpa using this
    simp [eventDelta, Array.toList_extract, hδ, hsz]
  have hDeltaT : eventDelta x t = δ ++ [Event.takeException (some ad.fault)] := by
    have hsz : t.events.size =
        x.events.size + (δ ++ [Event.takeException (some ad.fault)]).length := by
      have := congrArg List.length hAll; simpa using this
    simp [eventDelta, Array.toList_extract, hAll, hsz]
    exact List.take_of_length_le (by simp)
  have hv3T : dataVATraceV3 (eventDelta x t) = [] := by
    rw [hDeltaU] at hv3
    rw [hDeltaT]
    simp only [dataVATraceV3, List.filterMap_append] at hv3 ⊢
    rw [hv3]; rfl
  have hnsveT : NoSveDataZva x t := by
    intro e he
    rw [hDeltaT] at he
    rcases List.mem_append.1 he with h1 | h2
    · exact hnsve e (by rw [hDeltaU]; exact h1)
    · rcases List.mem_singleton.1 h2 with rfl
      rfl
  exact ⟨⟨EventsPrefixZva.of_append hAll, hv3T, hnsveT⟩, hAbortMem, hAbortLog⟩

end IsaWitness.Std.Leak
