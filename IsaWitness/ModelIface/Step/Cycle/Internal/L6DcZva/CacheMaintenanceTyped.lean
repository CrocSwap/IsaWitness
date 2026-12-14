/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.CacheQuietWalk

/-! # D378/A26/D1161: `CacheMaintenanceTyped` — DC/IC by-VA call V3-empty & SVE-free (Row 165) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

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
suffix `tail`) produces an append-only event log with empty `dataVATraceV3` and `NoSveDataZva`. -/
theorem cacheMaint_typed {s t : State} {k : AccessType} {cr : CacheRecord} {va : BitVec 64}
    {size : Int} {tail : AddressDescriptor → SailM Unit}
    (_hk : k = .AccessType_DC ∨ k = .AccessType_IC)
    (hDesc : ∀ a u, NewAccDesc k s = .ok a u →
      a.acctype = k ∧ u.regs = s.regs ∧ u.events = s.events)
    (hWalk : ∀ acc u (ad : AddressDescriptor) (m : State),
      acc.acctype = k → u.regs = s.regs → u.events = s.events →
      AArch64_TranslateAddress va acc true size u = .ok ad m →
      ∃ δ : List Event, m.regs = u.regs ∧ m.events.toList = u.events.toList ++ δ ∧
        dataVATraceV3 δ = [] ∧ ∀ e ∈ δ, sveDataEvent e = false)
    (hTail : ∀ ad m, tail ad m = .ok () t → t.events = m.events)
    (hr : (cacheTranslate k cr va size >>= tail) s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t := by
  obtain ⟨ad, m, htr, htl⟩ := bind_ok_cm hr
  obtain ⟨acc, u1, hnew, hta⟩ := bind_ok_cm htr
  obtain ⟨a, u0, hn0, hp0⟩ := bind_ok_cm hnew
  simp only [Pure.pure, EStateM.pure] at hp0
  cases hp0
  obtain ⟨hacc, hregs, hev⟩ := hDesc a u1 hn0
  obtain ⟨δ, _, happ, hv3, hsve⟩ :=
    hWalk { a with cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope }
      u1 ad m hacc hregs hev hta
  have hte : t.events = m.events := hTail ad m htl
  have happ' : t.events.toList = s.events.toList ++ δ := by rw [hte, happ, hev]
  exact walk_v3_empty_of_append happ' hv3 hsve

end IsaWitness.Std.Leak
