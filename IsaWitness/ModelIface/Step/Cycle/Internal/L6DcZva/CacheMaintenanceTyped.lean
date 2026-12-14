/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.CacheQuietWalk
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.CacheDescQuiet
public import IsaWitness.ModelIface.Step.Leak.Internal.L6WalkV3.Address

/-! # D378/A26/D1167: `CacheMaintenanceTyped` — DC/IC by-VA call V3-empty (Row 165) -/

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

/-- **D1167 `CacheMaintenanceTyped` (Row 165)**: a returning DC or IC by-VA maintenance operation
(`cacheTranslate k cr va size >>= tail`) under EL0 walk controls (`TLB off`, `RME off`, `EL2&0`,
`MDE = HDE = 0`) and `DataMemoryBacked` derives `EventsPrefix s t`, `NoSveData s t`, and empty
`dataVATraceV3` directly from `cacheDesc_quiet`, `translateAddress_walkEventV3`, and
`cache_quiet_walk` — with no assumed constructor or walk trace hypotheses. -/
theorem cacheMaint_typed {s t : State} {k : AccessType} {cr : CacheRecord} {va : BitVec 64}
    {size : Int} {c : Cfg} {tail : AddressDescriptor → SailM Unit}
    (hk : k = .AccessType_DC ∨ k = .AccessType_IC)
    (hAcc : ∀ a u, NewAccDesc k s = .ok a u →
      a.acctype = k ∧ a.el = EL0 ∧ Cycle.DataMemoryBacked u ∧ cfgAt u va = some c)
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : ∀ u, u.regs = s.regs → runVal (TranslationRegime EL0) u = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (reads : ∀ acc u (ad : AddressDescriptor) (m : State),
      acc.acctype = k →
      cfgAt u va = some c →
      AArch64_TranslateAddress va acc true size u = .ok ad m →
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
  have hfr := sysFrame_newAccDesc k s a u1 hn0
  have hregs : u1.regs = s.regs := congrArg (fun p => p.1) hfr
  have hev : u1.events = s.events := congrArg (fun p => p.2.2.1) hfr
  obtain ⟨hacc, hel0, hram, hcfg⟩ := hAcc a u1 hn0
  have hacc2 : ({ a with cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope } :
      AccessDescriptor).acctype = k := hacc
  have hel2 : ({ a with cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope } :
      AccessDescriptor).el = EL0 := hel0
  obtain ⟨pref, walk⟩ :=
    translateAddress_walkEventV3 va _ true size hel2 u1 m ad
      (hregs.symm ▸ htlb) (hregs.symm ▸ hrme) (hreg u1 hregs)
      (hregs.symm ▸ hmde) (hregs.symm ▸ hhde) hta
  have hq := cache_quiet_walk (by rw [hacc2]; exact hk) hram hcfg pref walk
    (reads _ u1 ad m hacc2 hcfg hta)
  have h1 := noDataV3_trans (noDataV3_of_events_eq hev) hq
  exact noDataV3_trans h1 (noDataV3_of_events_eq (hTail ad m htl))

end IsaWitness.Std.Leak
