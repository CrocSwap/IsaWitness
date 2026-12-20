/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemAtomic

@[expose] public noncomputable section
/-!
# D2731: Generator-facing `Orig` rules (`OWS`, `accInScopeB`, branch-pruning binds, `OrigPost`)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-! ## `OWS`: register-write side condition for `Orig` -/

def OWS (A B : OPred) {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) : Prop :=
  (∀ s m u, A s m u → B s m { u with regs := r.set v u.regs }) ∧
  (∀ regs : ArmFull.Regs, Register.SPESampleInFlight.get regs = false →
    Register.SPESampleInFlight.get (r.set v regs) = false)

theorem orig_writeReg_ows {A B : OPred} {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (h : OWS A B r v) : Orig A B (writeReg r v : M PUnit) :=
  orig_writeReg r v h.1 (fun u hu => h.2 u.regs hu)

theorem ows_F {α : Type} (B : OPred) (r : RegisterRef ArmFull.Regs α) (v : α)
    (hi : ∀ regs : ArmFull.Regs, Register.SPESampleInFlight.get regs = false →
      Register.SPESampleInFlight.get (r.set v regs) = false) : OWS OFF B r v :=
  ⟨fun _ _ _ h => h.elim, hi⟩

theorem ows_TT {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (hi : ∀ regs : ArmFull.Regs, Register.SPESampleInFlight.get regs = false →
      Register.SPESampleInFlight.get (r.set v regs) = false) :
    OWS OTT OTT r v :=
  ⟨fun _ _ u hu => hi u.regs hu, hi⟩

theorem ows_ET {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (hi : ∀ regs : ArmFull.Regs, Register.SPESampleInFlight.get regs = false →
      Register.SPESampleInFlight.get (r.set v regs) = false) :
    OWS OEL0 OTT r v :=
  ⟨fun _ _ u hu => hi u.regs (oel0_idle hu), hi⟩

theorem ows_EE_PSTATE (v : ProcState)
    (hel : ∀ regs : ArmFull.Regs, regs.PSTATE.EL = 0#2 → regs.PSTATE.nRW = 0#1 → v.EL = 0#2)
    (hnrw : ∀ regs : ArmFull.Regs, regs.PSTATE.EL = 0#2 → regs.PSTATE.nRW = 0#1 → v.nRW = 0#1) :
    OWS OEL0 OEL0 Register.PSTATE v := by
  refine ⟨fun s m u hu => ?_, fun _ h => h⟩
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := hu
  refine ⟨hctrl, hdis, ?_, hinv⟩
  have hel0 : u.regs.PSTATE.EL = 0#2 := hregs.el.symm.trans hctrl.el0
  have hnrw0 : u.regs.PSTATE.nRW = 0#1 := hregs.nrw.symm.trans hctrl.a64
  exact {
    el := hctrl.el0.trans (hel u.regs hel0 hnrw0).symm
    nrw := hctrl.a64.trans (hnrw u.regs hel0 hnrw0).symm
    feat := hregs.feat
    variant := hregs.variant
    b64 := hregs.b64, b128 := hregs.b128, b32 := hregs.b32, b2 := hregs.b2
    bInt := hregs.bInt, bBool := hregs.bBool, bSignal := hregs.bSignal, edscr_hde := hregs.edscr_hde
  }

theorem ows_EE_b64 (k : Bank_BitVec_64) (v : BitVec 64) (hn : inOriginBank64 k = false) :
    OWS OEL0 OEL0 (Regs.ref_BitVec_64 k) v := by
  refine ⟨fun s m u ⟨hctrl, hdis, hregs, hinv⟩ => ⟨hctrl, hdis, ?_, hinv⟩, fun _ h => h⟩
  exact {
    el := hregs.el, nrw := hregs.nrw, feat := hregs.feat, variant := hregs.variant
    b64 := fun k' hk' => by
      have hne : k' ≠ k := fun heq => by subst heq; rw [hn] at hk'; cases hk'
      simpa [Regs.ref_BitVec_64, RegMap.set_ne _ _ hne] using hregs.b64 k' hk'
    b128 := hregs.b128, b32 := hregs.b32, b2 := hregs.b2
    bInt := hregs.bInt, bBool := hregs.bBool, bSignal := hregs.bSignal, edscr_hde := hregs.edscr_hde
  }

theorem ows_EE_b128 (k : Bank_BitVec_128) (v : BitVec 128) (hn : inOriginBank128 k = false) :
    OWS OEL0 OEL0 (Regs.ref_BitVec_128 k) v := by
  refine ⟨fun s m u ⟨hctrl, hdis, hregs, hinv⟩ => ⟨hctrl, hdis, ?_, hinv⟩, fun _ h => h⟩
  exact {
    el := hregs.el, nrw := hregs.nrw, feat := hregs.feat, variant := hregs.variant
    b64 := hregs.b64
    b128 := fun k' hk' => by
      have hne : k' ≠ k := fun heq => by subst heq; rw [hn] at hk'; cases hk'
      simpa [Regs.ref_BitVec_128, RegMap.set_ne _ _ hne] using hregs.b128 k' hk'
    b32 := hregs.b32, b2 := hregs.b2
    bInt := hregs.bInt, bBool := hregs.bBool, bSignal := hregs.bSignal, edscr_hde := hregs.edscr_hde
  }

def inOriginBank32Write (k : Bank_BitVec_32) : Bool :=
  inOriginBank32 k || (k == Bank_BitVec_32._EDSCR)

theorem ows_EE_b32 (k : Bank_BitVec_32) (v : BitVec 32) (hn : inOriginBank32Write k = false) :
    OWS OEL0 OEL0 (Regs.ref_BitVec_32 k) v := by
  refine ⟨fun s m u ⟨hctrl, hdis, hregs, hinv⟩ => ⟨hctrl, hdis, ?_, hinv⟩, fun _ h => h⟩
  have h1 : inOriginBank32 k = false := (Bool.or_eq_false_iff.mp hn).1
  have h2 : (k == Bank_BitVec_32._EDSCR) = false := (Bool.or_eq_false_iff.mp hn).2
  have hne : Bank_BitVec_32._EDSCR ≠ k := fun heq => by subst heq; cases h2
  exact {
    el := hregs.el, nrw := hregs.nrw, feat := hregs.feat, variant := hregs.variant
    b64 := hregs.b64, b128 := hregs.b128
    b32 := fun k' hk' => by
      have hne' : k' ≠ k := fun heq => by subst heq; rw [h1] at hk'; cases hk'
      simpa [Regs.ref_BitVec_32, RegMap.set_ne _ _ hne'] using hregs.b32 k' hk'
    b2 := hregs.b2, bInt := hregs.bInt, bBool := hregs.bBool, bSignal := hregs.bSignal
    edscr_hde := by simpa [Register._EDSCR, Regs.ref_BitVec_32, RegMap.set_ne _ _ hne] using hregs.edscr_hde
  }

theorem ows_EE_b2 (k : Bank_BitVec_2) (v : BitVec 2) (hn : inOriginBank2 k = false) :
    OWS OEL0 OEL0 (Regs.ref_BitVec_2 k) v := by
  refine ⟨fun s m u ⟨hctrl, hdis, hregs, hinv⟩ => ⟨hctrl, hdis, ?_, hinv⟩, fun _ h => h⟩
  exact {
    el := hregs.el, nrw := hregs.nrw, feat := hregs.feat, variant := hregs.variant
    b64 := hregs.b64, b128 := hregs.b128, b32 := hregs.b32
    b2 := fun k' hk' => by
      have hne : k' ≠ k := fun heq => by subst heq; rw [hn] at hk'; cases hk'
      simpa [Regs.ref_BitVec_2, RegMap.set_ne _ _ hne] using hregs.b2 k' hk'
    bInt := hregs.bInt, bBool := hregs.bBool, bSignal := hregs.bSignal, edscr_hde := hregs.edscr_hde
  }

theorem ows_EE_bInt (k : Bank_Int) (v : Int) (hn : inOriginBankInt k = false) :
    OWS OEL0 OEL0 (Regs.ref_Int k) v := by
  refine ⟨fun s m u ⟨hctrl, hdis, hregs, hinv⟩ => ⟨hctrl, hdis, ?_, hinv⟩, fun _ h => h⟩
  exact {
    el := hregs.el, nrw := hregs.nrw, feat := hregs.feat, variant := hregs.variant
    b64 := hregs.b64, b128 := hregs.b128, b32 := hregs.b32, b2 := hregs.b2
    bInt := fun k' hk' => by
      have hne : k' ≠ k := fun heq => by subst heq; rw [hn] at hk'; cases hk'
      simpa [Regs.ref_Int, RegMap.set_ne _ _ hne] using hregs.bInt k' hk'
    bBool := hregs.bBool, bSignal := hregs.bSignal, edscr_hde := hregs.edscr_hde
  }

theorem ows_EE_bBool (k : Bank_Bool) (v : Bool) (hn : inOriginBankBool k = false) :
    OWS OEL0 OEL0 (Regs.ref_Bool k) v := by
  have hne_spe : Bank_Bool.SPESampleInFlight ≠ k := fun heq => by
    subst heq; exact Bool.noConfusion hn
  refine ⟨fun s m u ⟨hctrl, hdis, hregs, hinv⟩ => ⟨hctrl, hdis, ?_, hinv⟩, fun regs h => ?_⟩
  · exact {
      el := hregs.el, nrw := hregs.nrw, feat := hregs.feat, variant := hregs.variant
      b64 := hregs.b64, b128 := hregs.b128, b32 := hregs.b32, b2 := hregs.b2
      bInt := hregs.bInt
      bBool := fun k' hk' => by
        have hne : k' ≠ k := fun heq => by subst heq; rw [hn] at hk'; cases hk'
        simpa [Regs.ref_Bool, RegMap.set_ne _ _ hne] using hregs.bBool k' hk'
      bSignal := hregs.bSignal, edscr_hde := hregs.edscr_hde
    }
  · simpa [Register.SPESampleInFlight, Regs.ref_Bool, RegMap.set_ne _ _ hne_spe] using h

theorem ows_EE_speIdle_false : OWS OEL0 OEL0 (Regs.ref_Bool .SPESampleInFlight) false := by
  refine ⟨fun s m u ⟨hctrl, hdis, hregs, hinv⟩ => ⟨hctrl, hdis, ?_, hinv⟩, fun _ _ => Regs.ref_Bool_get_set_same _ _ _⟩
  exact {
    el := hregs.el, nrw := hregs.nrw, feat := hregs.feat, variant := hregs.variant
    b64 := hregs.b64, b128 := hregs.b128, b32 := hregs.b32, b2 := hregs.b2
    bInt := hregs.bInt, bSignal := hregs.bSignal
    bBool := fun k' hk' => by
      by_cases hkeq : k' = .SPESampleInFlight
      · subst hkeq
        show s.regs.bank_Bool .SPESampleInFlight = RegMap.set u.regs.bank_Bool .SPESampleInFlight false .SPESampleInFlight
        rw [RegMap.set_same]
        exact hctrl.idle
      · simpa [Regs.ref_Bool, RegMap.set_ne _ _ hkeq] using hregs.bBool k' hk'
    edscr_hde := hregs.edscr_hde
  }

theorem ows_EE_bSignal (k : Bank_Signal) (v : Signal) (hn : inOriginBankSignal k = false) :
    OWS OEL0 OEL0 (Regs.ref_Signal k) v := by
  refine ⟨fun s m u ⟨hctrl, hdis, hregs, hinv⟩ => ⟨hctrl, hdis, ?_, hinv⟩, fun _ h => h⟩
  exact {
    el := hregs.el, nrw := hregs.nrw, feat := hregs.feat, variant := hregs.variant
    b64 := hregs.b64, b128 := hregs.b128, b32 := hregs.b32, b2 := hregs.b2
    bInt := hregs.bInt, bBool := hregs.bBool
    bSignal := fun k' hk' => by
      have hne : k' ≠ k := fun heq => by subst heq; rw [hn] at hk'; cases hk'
      simpa [Regs.ref_Signal, RegMap.set_ne _ _ hne] using hregs.bSignal k' hk'
    edscr_hde := hregs.edscr_hde
  }

/-- Non-banked register write that leaves every `OriginRegsEq` field untouched (by `rfl`). -/
theorem ows_EE_direct {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (h1 : ∀ regs : Regs, (r.set v regs).PSTATE = regs.PSTATE)
    (h2 : ∀ regs : Regs, (r.set v regs).FeatureImpl = regs.FeatureImpl)
    (h3 : ∀ regs : Regs, (r.set v regs).VariantImplemented = regs.VariantImplemented)
    (h4 : ∀ regs : Regs, (r.set v regs).bank_BitVec_64 = regs.bank_BitVec_64)
    (h5 : ∀ regs : Regs, (r.set v regs).bank_BitVec_128 = regs.bank_BitVec_128)
    (h6 : ∀ regs : Regs, (r.set v regs).bank_BitVec_32 = regs.bank_BitVec_32)
    (h7 : ∀ regs : Regs, (r.set v regs).bank_BitVec_2 = regs.bank_BitVec_2)
    (h8 : ∀ regs : Regs, (r.set v regs).bank_Int = regs.bank_Int)
    (h9 : ∀ regs : Regs, (r.set v regs).bank_Bool = regs.bank_Bool)
    (h10 : ∀ regs : Regs, (r.set v regs).bank_Signal = regs.bank_Signal) :
    OWS OEL0 OEL0 r v := by
  refine ⟨fun s m u ⟨hctrl, hdis, hregs, hinv⟩ => ⟨hctrl, hdis, ?_, hinv⟩, fun regs h => ?_⟩
  · exact {
      el := by rw [h1]; exact hregs.el
      nrw := by rw [h1]; exact hregs.nrw
      feat := by rw [h2]; exact hregs.feat
      variant := by rw [h3]; exact hregs.variant
      b64 := fun k hk => by rw [h4]; exact hregs.b64 k hk
      b128 := fun k hk => by rw [h5]; exact hregs.b128 k hk
      b32 := fun k hk => by rw [h6]; exact hregs.b32 k hk
      b2 := fun k hk => by rw [h7]; exact hregs.b2 k hk
      bInt := fun k hk => by rw [h8]; exact hregs.bInt k hk
      bBool := fun k hk => by rw [h9]; exact hregs.bBool k hk
      bSignal := fun k hk => by rw [h10]; exact hregs.bSignal k hk
      edscr_hde := by change _get_EDSCR_Type_HDE (s.regs.bank_BitVec_32 ._EDSCR) = _get_EDSCR_Type_HDE ((r.set v u.regs).bank_BitVec_32 ._EDSCR); rw [h6]; exact hregs.edscr_hde
    }
  · show (r.set v regs).bank_Bool .SPESampleInFlight = false
    rw [h9]; exact h

/-! ## `PreSail.logEvent` (non-memory events) -/

def nonMemEventB : Sail.ConcurrencyInterfaceV1.Event → Bool
  | .memRead .. => false
  | .memWrite .. => false
  | _ => true

theorem orig_log {A B : OPred} (e : Sail.ConcurrencyInterfaceV1.Event) (hnm : nonMemEventB e = true)
    (hr : ORS A B) : Orig A B (PreSail.logEvent e : M Unit) := by
  have hsolo : soloEvent e = true := by cases e <;> simp [nonMemEventB] at hnm <;> rfl
  refine ⟨mr_log e hsolo, fun s m u hu _ => ?_⟩
  have hnev : newEvents u ((PreSail.logEvent e : M Unit) u) = [e] :=
    newEvents_of (by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, finSt, Array.toList_push])
  rw [hnev]
  have hcls : ClsTouchesEl0 s [e] := by
    intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    cases x <;> simp [nonMemEventB] at hnm <;> simp [Touches]
  have httw : TTWWritesInWalk s [e] := by
    intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    cases x <;> simp [nonMemEventB] at hnm <;> trivial
  have hrw : replayWrites [e] m = m := by
    cases e <;> simp [nonMemEventB] at hnm <;> rfl
  refine ⟨⟨hcls, httw⟩, ?_, fun hid => hid⟩
  intro a t ht
  simp only [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, EStateM.Result.ok.injEq] at ht
  rcases ht with ⟨_, rfl⟩
  rw [hrw]
  exact hr s m u _ hu rfl

/-! ## Branch-pruning and control-flow rules for `Gen.lean` -/

theorem orig_false {A B : OPred} {α : Type} (p : M α) (_hmr : MemReify p) (h : False) : Orig A B p :=
  h.elim

theorem orig_bind_noret {A C : OPred} {α β : Type} (p : M α) (f : α → M β)
    (hp : Orig A OFF p) (hmrf : ∀ a, MemReify (f a)) : Orig A C (p >>= f) :=
  orig_bind OFF p f hp (fun a => ⟨hmrf a, fun _ _ _ h => h.elim⟩)

theorem orig_readPSTATE_bind {B : OPred} {β : Type} (k : ProcState → M β)
    (hmr : ∀ w : ProcState, MemReify (k w))
    (hk : ∀ w : ProcState, w.EL = 0#2 → w.nRW = 0#1 → Orig OEL0 B (k w)) :
    Orig OEL0 B ((readReg Register.PSTATE : M ProcState) >>= k) := by
  refine ⟨mr_bind _ k (mr_readReg Register.PSTATE) hmr, fun s m u hu hside => ?_⟩
  have e : ((readReg Register.PSTATE : M ProcState) >>= k) u = k u.regs.PSTATE u := rfl
  rw [e] at hside ⊢
  exact (hk u.regs.PSTATE (oel0_el hu) (oel0_nrw hu)).2 s m u hu hside

theorem orig_readIdle_bind_gen {A B : OPred} {β : Type} (hA : OImp A OTT) (k : Bool → M β)
    (hmr : ∀ b : Bool, MemReify (k b))
    (hk : ∀ b : Bool, b = false → Orig A B (k b)) :
    Orig A B ((readReg Register.SPESampleInFlight : M Bool) >>= k) := by
  refine ⟨mr_bind _ k (mr_readReg Register.SPESampleInFlight) hmr, fun s m u hu hside => ?_⟩
  have e : ((readReg Register.SPESampleInFlight : M Bool) >>= k) u =
      k (Register.SPESampleInFlight.get u.regs) u := rfl
  rw [e] at hside ⊢
  exact (hk _ (hA s m u hu)).2 s m u hu hside

theorem orig_speEnabled_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hv : ∀ s m u, OEL0 s m u →
      Side armCls u.mem m (newEvents u ((StatisticalProfilingEnabled () : M Bool) u)) →
      ∀ a t, (StatisticalProfilingEnabled () : M Bool) u = .ok a t → a = false)
    (hq : Orig OEL0 OEL0 (StatisticalProfilingEnabled () : M Bool))
    (hmrk : ∀ b : Bool, MemReify (k b))
    (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((StatisticalProfilingEnabled () : M Bool) >>= k) := by
  refine ⟨mr_bind _ k hq.1 hmrk, fun s m u hu hside => ?_⟩
  obtain ⟨dp, hep, hmp⟩ := hq.1 u
  have hnp : newEvents u ((StatisticalProfilingEnabled () : M Bool) u) = dp := newEvents_of hep
  cases hpu : (StatisticalProfilingEnabled () : M Bool) u with
  | error e t =>
    rw [bind_err hpu] at hside ⊢
    have h1 := hq.2 s m u hu (by rw [hpu]; exact hside)
    rw [hpu] at h1
    exact ⟨h1.1, (fun _ _ h => by cases h), h1.2.2⟩
  | ok a t =>
    rw [bind_ok hpu] at hside ⊢
    rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
    obtain ⟨df, hef, _⟩ := hmrk a t
    have htot : (finSt (k a t)).events.toList = u.events.toList ++ (dp ++ df) := by
      rw [hef, hep, List.append_assoc]
    have hntot : newEvents u (k a t) = dp ++ df := newEvents_of htot
    have hnf : newEvents t (k a t) = df := newEvents_of hef
    rw [hntot, side_append] at hside
    have hside_p : Side armCls u.mem m (newEvents u ((StatisticalProfilingEnabled () : M Bool) u)) := by
      rw [hnp]; exact hside.1
    have ha : a = false := hv s m u hu hside_p a t hpu
    subst ha
    have h1 := hq.2 s m u hu hside_p
    have hB : OEL0 s (replayWrites dp m) t := by rw [← hnp]; exact h1.2.1 false t hpu
    have hside_f : Side armCls t.mem (replayWrites dp m) (newEvents t (k false t)) := by
      rw [hnf, hmp]; exact hside.2
    have h2 := hk.2 s (replayWrites dp m) t hB hside_f
    refine ⟨⟨?_, ?_⟩, ?_, fun hid => h2.2.2 (by have := h1.2.2 hid; rw [hpu] at this; exact this)⟩
    · rw [hntot]; exact clsTouchesEl0_append (by rw [← hnp]; exact h1.1.1) (by rw [← hnf]; exact h2.1.1)
    · rw [hntot]; exact ttwWritesInWalk_append (by rw [← hnp]; exact h1.1.2) (by rw [← hnf]; exact h2.1.2)
    · intro b v hv'
      rw [hntot, replayWrites_append]
      rw [← hnf]
      exact h2.2.1 b v hv'

theorem ok_bind {α β : Type} {p : M α} {f : α → M β} {u : St} {b : β} {t : St}
    (h : (p >>= f) u = .ok b t) : ∃ a v, p u = .ok a v ∧ f a v = .ok b t := by
  cases hp : p u with
  | ok a v => rw [bind_ok hp] at h; exact ⟨a, v, rfl, h⟩
  | error e v => rw [bind_err hp] at h; cases h

theorem ok_bind_side {α β : Type} {p : M α} {f : α → M β} {u : St} {m : Mem} {b : β} {t : St}
    (hmrp : MemReify p) (hmrf : ∀ a, MemReify (f a))
    (hside : Side armCls u.mem m (newEvents u ((p >>= f) u)))
    (h : (p >>= f) u = .ok b t) :
    ∃ a v, p u = .ok a v ∧ f a v = .ok b t ∧
      Side armCls u.mem m (newEvents u (p u)) ∧
      Side armCls v.mem (replayWrites (newEvents u (p u)) m) (newEvents v (f a v)) := by
  obtain ⟨a, v, hp, hf⟩ := ok_bind h
  obtain ⟨dp, hep, hmp⟩ := hmrp u
  have hnp : newEvents u (p u) = dp := newEvents_of hep
  rw [hp] at hep hmp; dsimp only [finSt] at hep hmp
  obtain ⟨df, hef, _⟩ := hmrf a v
  have htot : (finSt (f a v)).events.toList = u.events.toList ++ (dp ++ df) := by
    rw [hef, hep, List.append_assoc]
  have hntot : newEvents u ((p >>= f) u) = dp ++ df := by
    rw [bind_ok hp]; exact newEvents_of htot
  have hnf : newEvents v (f a v) = df := newEvents_of hef
  rw [hntot, side_append] at hside
  refine ⟨a, v, hp, hf, ?_, ?_⟩
  · rw [hnp]; exact hside.1
  · rw [hnf, hmp, hnp]; exact hside.2

/-- Feature-disabled bind rules for all 8 GB10-disabled features in `OriginControls`. -/
theorem orig_featFalse_bind {B : OPred} {β : Type} (f : Feature) (k : Bool → M β)
    (hf : ∀ s, OriginControls s → featureAt s.regs f = false)
    (hmr : ∀ b : Bool, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented f : M Bool) >>= k) :=
  orig_isFeatureImplemented_bind f false hf k hmr hk

theorem orig_noRme_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_RME : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_RME k (fun _ h => h.noRme) hmr hk

theorem orig_noLS64_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_LS64 : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_LS64 k (fun _ h => h.noLS64) hmr hk

theorem orig_noTHE_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_THE : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_THE k (fun _ h => h.noTHE) hmr hk

theorem orig_noTME_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_TME : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_TME k (fun _ h => h.noTME) hmr hk

theorem orig_noMTE2_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_MTE2 : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_MTE2 k (fun _ h => h.noMTE2) hmr hk

theorem orig_noSME_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_SME : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_SME k (fun _ h => h.noSME) hmr hk

theorem orig_noGCS_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_GCS : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_GCS k (fun _ h => h.noGCS) hmr hk

theorem orig_noSME2_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_SME2 : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_SME2 k (fun _ h => h.noSME2) hmr hk

theorem orig_haveRME_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((HaveRME () : M Bool) >>= k) :=
  orig_noRme_bind k hmr hk

theorem orig_haveTME_bind_gen {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((HaveTME () : M Bool) >>= k) :=
  orig_noTME_bind k hmr hk

theorem orig_haveMTE2Ext_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((HaveMTE2Ext () : M Bool) >>= k) :=
  orig_noMTE2_bind k hmr hk

theorem orig_haveSME_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((HaveSME () : M Bool) >>= k) :=
  orig_noSME_bind k hmr hk

theorem orig_haveSME2_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((HaveSME2 () : M Bool) >>= k) :=
  orig_noSME2_bind k hmr hk

theorem orig_haveGCS_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((HaveGCS () : M Bool) >>= k) :=
  orig_noGCS_bind k hmr hk

theorem orig_noMOPS_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_MOPS : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_MOPS k (fun _ h => h.noMOPS) hmr hk

theorem orig_noLS64_V_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_LS64_V : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_LS64_V k (fun _ h => h.noLS64_V) hmr hk

theorem orig_noLS64_ACCDATA_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((IsFeatureImplemented .FEAT_LS64_ACCDATA : M Bool) >>= k) :=
  orig_featFalse_bind .FEAT_LS64_ACCDATA k (fun _ h => h.noLS64_ACCDATA) hmr hk

/-! ## Decidable `accInScopeB` and `OrigPost` for `CreateAccDesc*` builders -/

def translateKindB : AccessType → Bool
  | .AccessType_GPR => true
  | .AccessType_IFETCH => true
  | .AccessType_ASIMD => true
  | .AccessType_SVE => true
  | _ => false

def accInScopeB (acc : AccessDescriptor) : Bool :=
  (acc.el == EL0) && (acc.ss == SecurityState.SS_NonSecure) &&
  translateKindB acc.acctype &&
  !acc.transactional && !acc.nonfault && !acc.firstfault &&
  !acc.ls64 && !acc.tagaccess && !acc.a32lsmd

def accDataReadB (acc : AccessDescriptor) : Bool :=
  accInScopeB acc && !(acc.acctype == .AccessType_IFETCH) && (acc.read || acc.write)

def accDataWriteB (acc : AccessDescriptor) : Bool :=
  accInScopeB acc && !(acc.acctype == .AccessType_IFETCH) && acc.write

theorem translateKind_of_b {t : AccessType} (h : translateKindB t = true) : OriginTranslateKind t := by
  cases t <;> simp [translateKindB] at h <;> simp [OriginTranslateKind]

theorem ss_eq_of_beq {a : SecurityState} (h : (a == SecurityState.SS_NonSecure) = true) :
    a = SecurityState.SS_NonSecure := by
  cases a <;> first | rfl | cases h

theorem accInScopeV2_of_b {acc : AccessDescriptor} (h : accInScopeB acc = true) : AccInScopeV2 acc := by
  simp only [accInScopeB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, ss_eq_of_beq h2, translateKind_of_b h3, h4, h5, h6, h7, h8, h9⟩

theorem accDataRead_of_b {acc : AccessDescriptor} (h : accDataReadB acc = true) :
    AccInScopeV2 acc ∧ acc.acctype ≠ .AccessType_IFETCH ∧ (acc.read = true ∨ acc.write = true) := by
  simp only [accDataReadB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨accInScopeV2_of_b h1, (fun heq => by rw [heq] at h2; cases h2), h3⟩

theorem accDataWrite_of_b {acc : AccessDescriptor} (h : accDataWriteB acc = true) :
    AccInScopeV2 acc ∧ acc.acctype ≠ .AccessType_IFETCH ∧ acc.write = true := by
  simp only [accDataWriteB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨accInScopeV2_of_b h1, (fun heq => by rw [heq] at h2; cases h2), h3⟩

/-- Postcondition on normal returns from `OEL0` (zero memory reads/writes, `Side` not needed). -/
def OrigPost {α : Type} (p : M α) (Q : α → Prop) : Prop :=
  ∀ s m u, OEL0 s m u → ∀ a t, p u = .ok a t → Q a

theorem orig_bind_post_gen {B : OPred} {α β : Type} (p : M α) (f : α → M β) (Q : α → Prop)
    (hpost : OrigPost p Q) (hp : Orig OEL0 OEL0 p)
    (hmrf : ∀ a, MemReify (f a))
    (hf : ∀ a, Q a → Orig OEL0 B (f a)) :
    Orig OEL0 B (p >>= f) := by
  refine ⟨mr_bind p f hp.1 hmrf, fun s m u hu hside => ?_⟩
  obtain ⟨dp, hep, hmp⟩ := hp.1 u
  have hnp : newEvents u (p u) = dp := newEvents_of hep
  cases hpu : p u with
  | error e t =>
    rw [bind_err hpu] at hside ⊢
    have h1 := hp.2 s m u hu (by rw [hpu]; exact hside)
    rw [hpu] at h1
    exact ⟨h1.1, (fun _ _ h => by cases h), h1.2.2⟩
  | ok a t =>
    rw [bind_ok hpu] at hside ⊢
    rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
    have hqa : Q a := hpost s m u hu a t hpu
    obtain ⟨df, hef, hmf⟩ := (hf a hqa).1 t
    have htot : (finSt (f a t)).events.toList = u.events.toList ++ (dp ++ df) := by
      rw [hef, hep, List.append_assoc]
    have hntot : newEvents u (f a t) = dp ++ df := newEvents_of htot
    have hnf : newEvents t (f a t) = df := newEvents_of hef
    rw [hntot, side_append] at hside
    have h1 := hp.2 s m u hu (by rw [hnp]; exact hside.1)
    have hB : OEL0 s (replayWrites dp m) t := by rw [← hnp]; exact h1.2.1 a t hpu
    have hside_f : Side armCls t.mem (replayWrites dp m) (newEvents t (f a t)) := by
      rw [hnf, hmp]; exact hside.2
    have h2 := (hf a hqa).2 s (replayWrites dp m) t hB hside_f
    refine ⟨⟨?_, ?_⟩, ?_, fun hid => h2.2.2 (by have := h1.2.2 hid; rw [hpu] at this; exact this)⟩
    · rw [hntot]; exact clsTouchesEl0_append (by rw [← hnp]; exact h1.1.1) (by rw [← hnf]; exact h2.1.1)
    · rw [hntot]; exact ttwWritesInWalk_append (by rw [← hnp]; exact h1.1.2) (by rw [← hnf]; exact h2.1.2)
    · intro b v hv
      rw [hntot, replayWrites_append]
      rw [← hnf]
      exact h2.2.1 b v hv

/-! ## `accInScopeB`-parameterized wrappers for our 4 memory leaves -/

theorem orig_translateAddress_b (hTE : SupplyTranslateEquiv) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (hacc : accInScopeB acc = true) :
    Orig OEL0 OEL0 (AArch64_TranslateAddress va acc aligned size) :=
  orig_translateAddress hTE va acc aligned size (accInScopeV2_of_b hacc)

theorem orig_memSingle_read_b (hTE : SupplyTranslateEquiv) (deps : MemSingleReadDeps)
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) (hacc : accDataReadB accdesc_in = true) :
    Orig OEL0 OEL0 (AArch64_MemSingle_read__1 address size accdesc_in aligned ispair) :=
  let ⟨h1, h2, h3⟩ := accDataRead_of_b hacc
  orig_memSingle_read hTE deps address size accdesc_in aligned ispair h1 h2 h3

theorem orig_memSingle_set_b (hTE : SupplyTranslateEquiv) (deps : MemSingleSetDeps)
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) (value_name : BitVec (size * 8)) (hacc : accDataWriteB accdesc_in = true) :
    Orig OEL0 OEL0 (AArch64_MemSingle_set__1 address size accdesc_in aligned ispair value_name) :=
  let ⟨h1, h2, h3⟩ := accDataWrite_of_b hacc
  orig_memSingle_set hTE deps address size accdesc_in aligned ispair value_name h1 h2 h3

theorem orig_memAtomic_b {k_size : Nat} (hTE : SupplyTranslateEquiv) (deps : MemAtomicDeps)
    (address : BitVec 64) (cmpoperand operand : BitVec k_size) (accdesc_in : AccessDescriptor)
    (hacc : accDataWriteB accdesc_in = true) :
    Orig OEL0 OEL0 (MemAtomic address cmpoperand operand accdesc_in) :=
  let ⟨h1, h2, h3⟩ := accDataWrite_of_b hacc
  orig_memAtomic hTE deps address cmpoperand operand accdesc_in h1 h2 h3

/-! ## `ok_bind` and `orig_ok` helpers (for `Spe.lean` and `Builders.lean`) -/


theorem orig_ok_regs {A B : OPred} {α : Type} {p : M α} (hp : Orig A B p)
    {s u t : State} {m : Mem} {a : α}
    (hu : A s m u) (hside : Side armCls u.mem m (newEvents u (p u))) (h : p u = .ok a t) :
    B s (replayWrites (newEvents u (p u)) m) t :=
  (hp.2 s m u hu hside).2.1 a t h

theorem accDataReadB_of_writeB {acc : AccessDescriptor} (h : accDataWriteB acc = true) :
    accDataReadB acc = true := by
  simp only [accDataWriteB, accDataReadB, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact ⟨h.1, Or.inr h.2⟩

theorem accInScopeB_of_readB {acc : AccessDescriptor} (h : accDataReadB acc = true) :
    accInScopeB acc = true := by
  simp only [accDataReadB, Bool.and_eq_true] at h
  exact h.1.1


def accInScopeNFB' (acc : AccessDescriptor) : Bool :=
  (acc.el == EL0) && (acc.ss == SecurityState.SS_NonSecure) &&
  translateKindB acc.acctype &&
  !acc.transactional && !acc.ls64 && !acc.tagaccess && !acc.a32lsmd

def accReadOrFetchNFB (acc : AccessDescriptor) : Bool :=
  accInScopeNFB' acc && ((acc.acctype == .AccessType_IFETCH) || acc.read || acc.write)

def accDataReadNFB (acc : AccessDescriptor) : Bool :=
  accInScopeNFB' acc && !(acc.acctype == .AccessType_IFETCH) && (acc.read || acc.write)

theorem accDataReadNFB_of_dataReadB {acc : AccessDescriptor} (h : accDataReadB acc = true) :
    accDataReadNFB acc = true := by
  simp only [accDataReadB, accInScopeB, accDataReadNFB, accInScopeNFB',
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem accDataReadNFB_of_dataWriteB {acc : AccessDescriptor} (h : accDataWriteB acc = true) :
    accDataReadNFB acc = true :=
  accDataReadNFB_of_dataReadB (accDataReadB_of_writeB h)

theorem accInScopeNFB'_of_dataReadNFB {acc : AccessDescriptor} (h : accDataReadNFB acc = true) :
    accInScopeNFB' acc = true := by
  simp only [accDataReadNFB, Bool.and_eq_true] at h; exact h.1.1

theorem accReadOrFetchNFB_of_dataReadNFB {acc : AccessDescriptor} (h : accDataReadNFB acc = true) :
    accReadOrFetchNFB acc = true := by
  simp only [accDataReadNFB, accReadOrFetchNFB, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact ⟨h.1.1, h.2.elim (Or.inl ∘ Or.inr) Or.inr⟩

def accDcB' (acc : AccessDescriptor) : Bool :=
  (acc.el == EL0) && (acc.ss == SecurityState.SS_NonSecure) &&
  !acc.read &&
  (((acc.acctype == .AccessType_DC) && !acc.write) ||
   ((acc.acctype == .AccessType_IC) && !acc.write) ||
   ((acc.acctype == .AccessType_DCZero) && acc.write)) &&
  !acc.transactional && !acc.nonfault && !acc.firstfault &&
  !acc.ls64 && !acc.tagaccess && !acc.a32lsmd

theorem accInScopeNFB'_of_inScopeB {acc : AccessDescriptor} (h : accInScopeB acc = true) :
    accInScopeNFB' acc = true := by
  simp only [accInScopeB, accInScopeNFB', Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem accInScopeNFB'_of_readOrFetch {acc : AccessDescriptor} (h : accReadOrFetchNFB acc = true) :
    accInScopeNFB' acc = true := by
  simp only [accReadOrFetchNFB, Bool.and_eq_true] at h; exact h.1

theorem accReadOrFetchNFB_of_dataReadB {acc : AccessDescriptor} (h : accDataReadB acc = true) :
    accReadOrFetchNFB acc = true := by
  simp only [accDataReadB, accReadOrFetchNFB, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  refine ⟨accInScopeNFB'_of_inScopeB h.1.1, ?_⟩
  rcases h.2 with hr | hw
  · exact Or.inl (Or.inr hr)
  · exact Or.inr hw

theorem accReadOrFetchNFB_of_dataWriteB {acc : AccessDescriptor} (h : accDataWriteB acc = true) :
    accReadOrFetchNFB acc = true :=
  accReadOrFetchNFB_of_dataReadB (accDataReadB_of_writeB h)

theorem accInScopeB_of_writeB {acc : AccessDescriptor} (h : accDataWriteB acc = true) :
    accInScopeB acc = true := by
  simp only [accDataWriteB, Bool.and_eq_true] at h
  exact h.1.1

theorem orig_ite_gen {A B : OPred} {α : Type} (c : Prop) [Decidable c] (p q : M α)
    (hp : c → Orig A B p) (hq : ¬ c → Orig A B q) : Orig A B (if c then p else q) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hp hc
  · rw [ite_eq_right hc]; exact hq hc

theorem orig_iteE {A B : OPred} {ε α : Type} (c : Prop) [Decidable c] (p q : ExceptT ε M α)
    (hp : c → Orig A B p.run) (hq : ¬ c → Orig A B q.run) : Orig A B (if c then p else q).run := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hp hc
  · rw [ite_eq_right hc]; exact hq hc

theorem orig_assert_bind_gen {A B : OPred} {β : Type} (c : Bool) (msg : String)
    (f : Unit → M β) (hf : c = true → Orig A B (f ())) :
    Orig A B ((ArmFull.assert c msg : M Unit) >>= f) := by
  cases c with
  | false =>
    have e : ((ArmFull.assert false msg : M Unit) >>= f) = EStateM.throw (.Assertion msg) := by
      funext u; rfl
    rw [e]; exact orig_throw _
  | true =>
    have e : ((ArmFull.assert true msg : M Unit) >>= f) = f () := by funext u; rfl
    rw [e]; exact hf rfl

theorem orig_assert_bindE {A B : OPred} {ε β : Type} (c : Bool) (msg : String)
    (f : Unit → ExceptT ε M β) (hf : c = true → Orig A B (f ()).run) :
    Orig A B (((monadLift (ArmFull.assert c msg : M Unit) : ExceptT ε M Unit) >>= f).run) := by
  cases c with
  | false =>
    have e : (((monadLift (ArmFull.assert false msg : M Unit) : ExceptT ε M Unit) >>= f).run) =
        EStateM.throw (.Assertion msg) := by funext u; rfl
    rw [e]; exact orig_throw _
  | true =>
    have e : (((monadLift (ArmFull.assert true msg : M Unit) : ExceptT ε M Unit) >>= f).run) =
        (f ()).run := by funext u; rfl
    rw [e]; exact hf rfl

theorem orig_readPSTATE_bindE {B : OPred} {ε β : Type} (f : ArmFull.ProcState → ExceptT ε M β)
    (hmr : ∀ w : ArmFull.ProcState, MemReify (f w).run)
    (hf : ∀ w : ArmFull.ProcState, w.EL = 0#2 → w.nRW = 0#1 → Orig OEL0 B (f w).run) :
    Orig OEL0 B ((liftM (readReg ArmFull.Register.PSTATE : M ArmFull.ProcState) :
      ExceptT ε M ArmFull.ProcState) >>= f).run := by
  have e : ((liftM (readReg ArmFull.Register.PSTATE : M ArmFull.ProcState) :
      ExceptT ε M ArmFull.ProcState) >>= f).run =
      ((readReg ArmFull.Register.PSTATE : M ArmFull.ProcState) >>= fun a => (f a).run) := by
    funext s
    show (ExceptT.bind (ExceptT.lift _) f).run s = _
    simp only [ExceptT.bind, ExceptT.lift, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
      Bind.bind, EStateM.bind, Functor.map, EStateM.map]
    rfl
  rw [e]
  exact orig_readPSTATE_bind (fun a => (f a).run) hmr hf

theorem orig_bind_postE_gen {B : OPred} {ε α β : Type} (p : M α)
    (f : α → ExceptT ε M β) (Q : α → Prop)
    (hpost : OrigPost p Q) (hp : Orig OEL0 OEL0 p)
    (hmrf : ∀ a, MemReify (f a).run)
    (hf : ∀ a, Q a → Orig OEL0 B (f a).run) :
    Orig OEL0 B ((liftM p : ExceptT ε M α) >>= f).run := by
  have e : ((liftM p : ExceptT ε M α) >>= f).run = (p >>= fun a => (f a).run) := by
    funext s
    show (ExceptT.bind (ExceptT.lift p) f).run s = _
    simp only [ExceptT.bind, ExceptT.lift, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
      Bind.bind, EStateM.bind, Functor.map, EStateM.map]
    cases p s <;> rfl
  rw [e]
  exact orig_bind_post_gen p (fun a => (f a).run) Q hpost hp hmrf hf

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
