/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutCompose
public import IsaWitness.Std.Arch.Fetch.FetchTransport

/-! # D369: `CutCoupled` for the non-call steps

The real and flat executions take the same non-call step. These steps write no memory and emit no events, so each
one is an empty completed cut (`MemDoneCut.empty`). `bump`, `skip` and `choose` change only draw counters.
`setRegs` needs the EL0 translation configuration unchanged (`hc`). `peek` and `test` need the same read or test
value. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

/-- The EL0 byte view depends only on the translation configuration and memory. -/
theorem el0ReadByte_of_cfg {s t : State} (hc : ∀ q, cfgAt t q = cfgAt s q) (hm : t.mem = s.mem) (q : BitVec 64) :
    el0ReadByte? t q = el0ReadByte? s q := by
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  simp only [el0ReadByte?, hc q, hmo, hm]

theorem el0ReadByte_of_regs {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) (q : BitVec 64) :
    el0ReadByte? t q = el0ReadByte? s q :=
  el0ReadByte_of_cfg (fun q => Translate.Proof.cfgAt_regs_only s t q hr) hm q

/-- A step that keeps events and memory and does not change the configuration is an empty completed cut. -/
theorem MemDoneCut.of_frame {s t : State} (he : t.events = s.events) (hm : t.mem = s.mem)
    (hc : ∀ q, cfgAt t q = cfgAt s q) : MemDoneCut s t [] [] :=
  MemDoneCut.empty he (fun q _ b h => by rwa [el0ReadByte_of_cfg hc hm] at h)

theorem MemDoneCut.of_regs {s t : State} (he : t.events = s.events) (hm : t.mem = s.mem)
    (hr : t.regs = s.regs) : MemDoneCut s t [] [] :=
  MemDoneCut.of_frame he hm (fun q => Translate.Proof.cfgAt_regs_only s t q hr)

theorem skipState_frame (ks : List Nat) (s : State) :
    (skipState ks s).regs = s.regs ∧ (skipState ks s).mem = s.mem ∧ (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih =>
    have := ih (bumpState k s)
    simp only [skipState, List.foldl] at this ⊢
    exact this

variable {H : Handler} {A : AccFnR} {W : WriteFnR}

theorem CutCoupled.bump {site : Nat} {k : Prog} {s f : State}
    (h : CutCoupled H A W k (bumpState site s) (bumpState site f)) : CutCoupled H A W (.bump site k) s f :=
  ⟨MemDoneCut.of_regs rfl rfl rfl, h⟩

theorem CutCoupled.skip {ks : Regs → List Nat} {k : Prog} {s f : State}
    (h : CutCoupled H A W k (skipState (ks s.regs) s) (skipState (ks f.regs) f)) :
    CutCoupled H A W (.skip ks k) s f :=
  have fr := skipState_frame (ks s.regs) s
  ⟨MemDoneCut.of_regs fr.2.2 fr.2.1 fr.1, h⟩

theorem CutCoupled.setRegs {g : State → Regs → Regs} {fp : Footprint} {frames : ∀ s, fp.Frames (g s)} {k : Prog}
    {s f : State} (hc : ∀ q, cfgAt { s with regs := g s s.regs } q = cfgAt s q)
    (h : CutCoupled H A W k { s with regs := g s s.regs } { f with regs := g f f.regs }) :
    CutCoupled H A W (.setRegs g fp frames k) s f :=
  ⟨MemDoneCut.of_frame rfl rfl hc, h⟩

theorem CutCoupled.peek {α : Type} {g : Regs → α} {k : α → Prog} {s f : State} (hg : g s.regs = g f.regs)
    (h : CutCoupled H A W (k (g s.regs)) s f) : CutCoupled H A W (.peek g k) s f :=
  ⟨hg, h⟩

theorem CutCoupled.test {c : State → Bool} {t e : Prog} {s f : State} (hc : c s = c f)
    (h : if c s then CutCoupled H A W t s f else CutCoupled H A W e s f) : CutCoupled H A W (.test c t e) s f :=
  ⟨hc, h⟩

/-- A safe (pure) draw keeps the state but for its counter, so it is an empty completed cut. -/
theorem CutCoupled.choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} {s f t g : State} {v : α}
    (hu : u.Safe) (hs : u.run (nextLabel site s) (bumpState site s) = .ok v t)
    (hf : u.run (nextLabel site f) (bumpState site f) = .ok v g)
    (h : CutCoupled H A W (k v) t g) : CutCoupled H A W (.choose site u k) s f := by
  obtain ⟨v', hp⟩ := undef_pure u hu (nextLabel site s) (bumpState site s)
  rw [hs] at hp
  injection hp with _ ht
  subst ht
  exact ⟨v, bumpState site s, g, hs, hf, MemDoneCut.of_regs rfl rfl rfl, h⟩

end

end IsaWitness.Std.Leak
