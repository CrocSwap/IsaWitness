/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.CacheQuietWalk

/-! # D378/A26/D1167: `CacheMaintenanceTyped` — DC/IC by-VA call V3-empty & SVE-free (Row 165) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A IsaWitness.ModelIface.Step.Cycle.L3A

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- The DC / IC by-VA descriptor constructor followed by aligned translation. -/
def cacheTranslate (k : AccessType) (cr : CacheRecord) (va : BitVec 64) (size : Int) :
    SailM AddressDescriptor :=
  (NewAccDesc k >>= fun a => pure { a with
    cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope }) >>=
    fun acc => AArch64_TranslateAddress va acc true size

private theorem bind_ok_cm {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

/-- A returning DC/IC by-VA maintenance operation (`cacheTranslate` followed by an event-free
suffix `tail`) derives `EventsPrefix s t`, `NoSveData s t`, and empty `dataVATraceV3` from
`cache_quiet_walk` (using `DataMemoryBacked`, `WalkEventV3`, and abstract walk reads). -/
theorem cacheMaint_typed {s t : State} {k : AccessType} {cr : CacheRecord} {va : BitVec 64}
    {size : Int} {c : Cfg} {tail : AddressDescriptor → SailM Unit}
    (hk : k = .AccessType_DC ∨ k = .AccessType_IC)
    (hDesc : ∀ a u, NewAccDesc k s = .ok a u →
      a.acctype = k ∧ Cycle.DataMemoryBacked u ∧ cfgAt u va = some c ∧ u.events = s.events)
    (hWalk : ∀ acc u (ad : AddressDescriptor) (m : State),
      acc.acctype = k →
      AArch64_TranslateAddress va acc true size u = .ok ad m →
      EventsPrefix u m ∧ (∀ ev ∈ eventDelta u m, WalkEventV3 ev) ∧
        ∀ pa len v ak tag, Event.memRead pa len v ak tag ∈ eventDelta u m →
          pa ∈ (translate c (memOf u) (accessOf acc true) va).reads)
    (hTail : ∀ ad m, tail ad m = .ok () t → t.events = m.events)
    (hr : (cacheTranslate k cr va size >>= tail) s = .ok () t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨ad, m, htr, htl⟩ := bind_ok_cm hr
  obtain ⟨acc, u1, hnew, hta⟩ := bind_ok_cm htr
  obtain ⟨a, u0, hn0, hp0⟩ := bind_ok_cm hnew
  simp only [Pure.pure, EStateM.pure] at hp0
  cases hp0
  obtain ⟨hacc, hram, hcfg, hev⟩ := hDesc a u1 hn0
  have hacc2 : ({ a with cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope } :
      AccessDescriptor).acctype = k := hacc
  obtain ⟨pref, walk, reads⟩ := hWalk _ u1 ad m hacc2 hta
  have hq := cache_quiet_walk (by rw [hacc2]; exact hk) hram hcfg pref walk reads
  have h1 := noDataV3_trans (noDataV3_of_events_eq hev) hq
  exact noDataV3_trans h1 (noDataV3_of_events_eq (hTail ad m htl))

end IsaWitness.Std.Leak
