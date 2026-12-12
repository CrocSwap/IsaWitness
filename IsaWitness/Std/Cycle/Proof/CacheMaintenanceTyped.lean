/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CacheQuietWalk
public import IsaWitness.Std.Cycle.Proof.DcVa.CacheDescQuiet

/-! # D378/A26 CacheMaintenanceTyped: a DC / IC by-VA operation contributes no V3 data

The VA form of a DC or IC maintenance operation (`DC CVAC`, `IC IVAU`, ...) builds its descriptor with the cache
constructor `NewAccDesc k` (`k ∈ {DC, IC}`), translates the address aligned, and then runs a suffix. From a strong
state under the host regime, the constructor followed by the translation (fault or not) only appends events, has an
empty V3 data trace and keeps the registers (`cacheTranslate_typed`). With a suffix that adds no events, the whole
operation has an empty V3 trace and no SVE data event, whether it ends normally (`cacheMaint_typed`) or raises from
the suffix (`cacheMaint_typed_error`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

private theorem bind_ok_elimC {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

private theorem bind_err_elimC {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {e : Error exception}
    (h : (x >>= k) s = .error e t) : x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ k a u = .error e t := by
  change EStateM.bind x k s = .error e t at h
  cases ox : x s with
  | error e' u => simp [EStateM.bind, ox] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl rfl
  | ok a u => simp [EStateM.bind, ox] at h; exact Or.inr ⟨a, u, rfl, h⟩

public section

/-- The DC / IC by-VA descriptor constructor followed by the aligned translation. -/
@[expose] def cacheTranslate (k : AccessType) (cr : CacheRecord) (va : BitVec 64) (size : Int) :
    SailM AddressDescriptor :=
  (NewAccDesc k >>= fun a => pure { a with
    cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope }) >>=
    fun acc => AArch64_TranslateAddress va acc true size

/-- **Constructor and walk.** -/
theorem cacheTranslate_typed {W : Footprint} {sX s u : State} {va : BitVec 64} {ad : AddressDescriptor}
    (gap : GapCtx W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (cr : CacheRecord) (k : AccessType) (hk : k = .AccessType_DC ∨ k = .AccessType_IC) (size : Int)
    (h : cacheTranslate k cr va size s = .ok ad u) :
    EventsPrefix s u ∧ dataVATraceV3 (eventDelta s u) = [] ∧ NoSveData s u ∧ u.regs = s.regs := by
  obtain ⟨acc, t, hc, htr⟩ := bind_ok_elimC h
  obtain ⟨acc0, t0, c, hc0, hr, hm, -, I, -, -⟩ := dcConstruct gap inv va cr k hk
  have e := hc0.symm.trans hc
  injection e with ea et
  rw [← ea, ← et] at htr
  have hq : t0.events = s.events := (cacheDesc_quiet k cr s t0 acc0 hc0).1
  have scope : DcScope s va acc0 c := I.same_regs_mem hr.symm hm.symm
  obtain ⟨pref, -, nil, regs, -⟩ := cache_quiet_walk gap inv host scope hr hm htr
  have hd : eventDelta s u = eventDelta t0 u := by unfold eventDelta; rw [← hq]
  have nil' : dataVATraceV3 (eventDelta s u) = [] := by rw [hd]; exact nil
  exact ⟨(EventsPrefix.of_eq hq).trans pref, nil', noSveData_of_traceNilV3 nil', regs⟩

private theorem typed_of_suffix {s u y : State} (hp : EventsPrefix s u) (hn : dataVATraceV3 (eventDelta s u) = [])
    (hy : y.events = u.events) :
    EventsPrefix s y ∧ dataVATraceV3 (eventDelta s y) = [] ∧ NoSveData s y := by
  have hd : eventDelta s y = eventDelta s u := by unfold eventDelta; rw [hy]
  have nil : dataVATraceV3 (eventDelta s y) = [] := by rw [hd]; exact hn
  exact ⟨hp.trans (EventsPrefix.of_eq hy), nil, noSveData_of_traceNilV3 nil⟩

/-- **CacheMaintenanceTyped**, normal end. -/
theorem cacheMaint_typed {W : Footprint} {sX s y : State} {va : BitVec 64}
    (gap : GapCtx W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (cr : CacheRecord) (k : AccessType) (hk : k = .AccessType_DC ∨ k = .AccessType_IC) (size : Int)
    (suf : AddressDescriptor → SailM Unit)
    (quiet : ∀ ad x z, suf ad x = .ok () z → z.events = x.events)
    (h : (cacheTranslate k cr va size >>= suf) s = .ok () y) :
    EventsPrefix s y ∧ dataVATraceV3 (eventDelta s y) = [] ∧ NoSveData s y := by
  obtain ⟨ad, u, h1, h2⟩ := bind_ok_elimC h
  obtain ⟨hp, hn, -, -⟩ := cacheTranslate_typed gap inv host cr k hk size h1
  exact typed_of_suffix hp hn (quiet ad u y h2)

/-- **CacheMaintenanceTyped**, raised from the suffix (for example a data abort on a faulting translation). -/
theorem cacheMaint_typed_error {W : Footprint} {sX s y : State} {va : BitVec 64} {e : Error exception}
    (gap : GapCtx W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (cr : CacheRecord) (k : AccessType) (hk : k = .AccessType_DC ∨ k = .AccessType_IC) (size : Int)
    (suf : AddressDescriptor → SailM Unit)
    (quiet : ∀ ad x z (e' : Error exception), suf ad x = .error e' z → z.events = x.events)
    (h : (cacheTranslate k cr va size >>= suf) s = .error e y)
    (ok : ∃ ad u, cacheTranslate k cr va size s = .ok ad u) :
    EventsPrefix s y ∧ dataVATraceV3 (eventDelta s y) = [] ∧ NoSveData s y := by
  obtain ⟨ad0, u0, h0⟩ := ok
  rcases bind_err_elimC h with h1 | ⟨ad, u, h1, h2⟩
  · rw [h0] at h1; cases h1
  · obtain ⟨hp, hn, -, -⟩ := cacheTranslate_typed gap inv host cr k hk size h1
    exact typed_of_suffix hp hn (quiet ad u y e h2)

end
end IsaWitness.Std.Cycle.Proof.DcVa
