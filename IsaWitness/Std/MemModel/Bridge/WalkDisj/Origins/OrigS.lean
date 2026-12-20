/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Pred
public import IsaWitness.Std.MemModel.Bridge.EL0.Pred

@[expose] public noncomputable section
/-!
# D2758: `OrigS E A B` = `Orig A B` plus "an SEE error is raised only from an `E` state"

`__DecodeExecute` catches an SEE error (`EL0.seeErr`) and retries `__TryDecodeExecute` from the
state the error was raised in, so proving `Orig` of the top needs that state. `OSee E A p` says:
from an `A` state, an SEE error of `p` ends in an `E` state (against the replayed reference memory),
as a normal return ends in `B`. `OrigS E A B p := Orig A B p ∧ OSee E A p`; `Orig` and every
existing `Orig` proof are unchanged (`Origins/Pred.lean` is not edited), and `orig_of_origS`
forgets the clause.

`E` is the entry predicate of the run (`OEL0`, or a strengthening such as `OriginsSupply ∧ OEL0`):
a throw needs `OThrowOK E A e` (free when `A` implies `E`, otherwise a proof that `e` is not SEE),
and a `tryCatch` runs a non-SEE handler from `OTT` and an SEE handler from `E`. A part that never
raises an SEE error (`NoSEE`, e.g. a memory leaf) gets `OSee` for any `E` and `A`
(`origS_of_nosee`). The generic `ClosedCore` lemmas are `EL0/Closure.lean`'s (their throw rule
already asks for a non-SEE error), and `EL0.NI` states that a rethrown `PreSailME`/`SailME`
error is not SEE.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-! ## The clause and the property -/

/-- From an `A` state, an SEE error of `p` ends in an `E` state. -/
def OSee (E A : OPred) {α : Type} (p : M α) : Prop :=
  ∀ (s : State) (m_ref : Mem) (u : State), A s m_ref u →
    Side armCls u.mem m_ref (newEvents u (p u)) →
    ∀ e t, p u = .error e t → EL0.seeErr e = true →
      E s (replayWrites (newEvents u (p u)) m_ref) t

/-- `Orig A B p` plus `OSee E A p`. -/
def OrigS (E A B : OPred) {α : Type} (p : M α) : Prop := Orig A B p ∧ OSee E A p

theorem orig_of_origS {E A B : OPred} {α : Type} {p : M α} (h : OrigS E A B p) : Orig A B p := h.1

/-- Every error of `p` is non-SEE. -/
def NoSEE {α : Type} (p : M α) : Prop := ∀ u e t, p u = .error e t → EL0.seeErr e = false

theorem osee_of_nosee {E A : OPred} {α : Type} {p : M α} (h : NoSEE p) : OSee E A p :=
  fun _ _ u _ _ e t he hs => by rw [h u e t he] at hs; cases hs

theorem origS_of_nosee {E A B : OPred} {α : Type} {p : M α} (hp : Orig A B p) (hn : NoSEE p) :
    OrigS E A B p :=
  ⟨hp, osee_of_nosee hn⟩

theorem nosee_of_ok {α : Type} {p : M α} (h : ∀ u, ∃ a t, p u = .ok a t) : NoSEE p := by
  intro u e t he
  obtain ⟨a, t', h'⟩ := h u
  rw [h'] at he; cases he

theorem nosee_bind {α β : Type} (p : M α) (f : α → M β) (hp : NoSEE p) (hf : ∀ a, NoSEE (f a)) :
    NoSEE (p >>= f) := by
  intro u e t he
  cases hpu : p u with
  | ok a t' => rw [bind_ok hpu] at he; exact hf a t' e t he
  | error e' t' => rw [bind_err hpu] at he; cases he; exact hp u _ _ hpu

theorem nosee_throw {α : Type} (e : Sail.Error ArmFull.exception) (he : EL0.seeErr e = false) :
    NoSEE (EStateM.throw e : M α) := by
  intro u e' t h
  have : (EStateM.throw e : M α) u = .error e u := rfl
  rw [this] at h; cases h; exact he

/-- The entry predicate `E` at a throw from `A`. -/
def OThrowOK (E A : OPred) (e : Sail.Error ArmFull.exception) : Prop :=
  EL0.seeErr e = true → OImp A E

theorem othrowOK_E (E : OPred) (e : Sail.Error ArmFull.exception) : OThrowOK E E e :=
  fun _ => oimp_refl _
theorem othrowOK_F (E : OPred) (e : Sail.Error ArmFull.exception) : OThrowOK E OFF e :=
  fun _ => oimp_F _
theorem othrowOK_N (E A : OPred) (e : Sail.Error ArmFull.exception) (h : EL0.seeErr e = false) :
    OThrowOK E A e :=
  fun h' => by rw [h] at h'; cases h'

/-! ## Rules -/

theorem origS_weaken {E A A' B B' : OPred} {α : Type} (p : M α) (hp : OrigS E A' B' p)
    (ha : OImp A A') (hb : OImp B' B) : OrigS E A B p :=
  ⟨orig_weaken p hp.1 ha hb, fun s m u hu => hp.2 s m u (ha s m u hu)⟩

theorem origS_pure {E A B : OPred} {α : Type} (a : α) (hr : ORS A B) :
    OrigS E A B (pure a : M α) :=
  origS_of_nosee (orig_pure a hr) (nosee_of_ok fun u => ⟨a, u, rfl⟩)

theorem origS_readReg {E A B : OPred} {α : Type} (r : RegisterRef ArmFull.Regs α) (hr : ORS A B) :
    OrigS E A B (readReg r : M α) :=
  origS_of_nosee (orig_readReg r hr) (nosee_of_ok fun _ => ⟨_, _, rfl⟩)

theorem origS_occ {E A B : OPred} (n : Nat) (hr : ORS A B) :
    OrigS E A B (occLabel n : M ChoiceLabel) :=
  origS_of_nosee (orig_occ n hr) (nosee_of_ok fun _ => ⟨_, _, rfl⟩)

theorem origS_chooseAt {E A B : OPred} (q : Sail.Primitive) (l : ChoiceLabel) (hr : ORS A B) :
    OrigS E A B (PreSail.chooseAt q l : M q.reflect) :=
  origS_of_nosee (orig_chooseAt q l hr) (nosee_of_ok fun _ => ⟨_, _, rfl⟩)

theorem origS_choose {E A B : OPred} (q : Sail.Primitive) (hr : ORS A B) :
    OrigS E A B (PreSail.choose q : M q.reflect) :=
  origS_of_nosee (orig_choose q hr) (nosee_of_ok fun _ => ⟨_, _, rfl⟩)

theorem origS_writeReg {E A B : OPred} {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (hw : ∀ s m u, A s m u → B s m {u with regs := r.set v u.regs})
    (hid : ∀ u : St, Register.SPESampleInFlight.get u.regs = false →
      Register.SPESampleInFlight.get (r.set v u.regs) = false) :
    OrigS E A B (writeReg r v : M PUnit) :=
  origS_of_nosee (orig_writeReg r v hw hid) (nosee_of_ok fun _ => ⟨_, _, rfl⟩)

theorem origS_throw {E A B : OPred} {α : Type} (e : Sail.Error ArmFull.exception)
    (ho : OThrowOK E A e) : OrigS E A B (EStateM.throw e : M α) := by
  refine ⟨orig_throw e, fun s m u hu _ e' t' he hse => ?_⟩
  have hnev : newEvents u ((EStateM.throw e : M α) u) = [] :=
    newEvents_of (d := []) (by simp [EStateM.throw, finSt])
  rw [hnev]
  have h1 : (EStateM.throw e : M α) u = .error e u := rfl
  rw [h1] at he; cases he
  exact ho hse s m u hu

/-- Every throw from `E` (the SEE ones end in `E` at once). -/
theorem origS_throwAllE {E B : OPred} {α : Type} (e : Sail.Error ArmFull.exception) :
    OrigS E E B (EStateM.throw e : M α) :=
  origS_throw e (othrowOK_E E e)

/-- `p >>= f` where `f a` is needed only at the values `R a` that `p` returns from `A`. -/
theorem origS_bind_gen {E A C : OPred} (B : OPred) {α β : Type} (p : M α) (f : α → M β)
    (R : α → Prop) (hp : OrigS E A B p) (hmrf : ∀ a, MemReify (f a))
    (hR : ∀ s m u a t, A s m u → Side armCls u.mem m (newEvents u (p u)) → p u = .ok a t → R a)
    (hf : ∀ a, R a → OrigS E B C (f a)) : OrigS E A C (p >>= f) := by
  refine ⟨⟨mr_bind p f hp.1.1 hmrf, fun s m u hu hside => ?_⟩, fun s m u hu hside e' t' he hse => ?_⟩
  · obtain ⟨dp, hep, hmp⟩ := hp.1.1 u
    have hnp : newEvents u (p u) = dp := newEvents_of hep
    cases hpu : p u with
    | error e t =>
      rw [bind_err hpu] at hside ⊢
      have h1 := hp.1.2 s m u hu (by rw [hpu]; exact hside)
      rw [hpu] at h1
      exact ⟨h1.1, (fun _ _ h => by cases h), h1.2.2⟩
    | ok a t =>
      rw [bind_ok hpu] at hside ⊢
      rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
      obtain ⟨df, hef, hmf⟩ := hmrf a t
      have htot : (finSt (f a t)).events.toList = u.events.toList ++ (dp ++ df) := by
        rw [hef, hep, List.append_assoc]
      have hntot : newEvents u (f a t) = dp ++ df := newEvents_of htot
      have hnf : newEvents t (f a t) = df := newEvents_of hef
      rw [hntot, side_append] at hside
      have hfa := hf a (hR s m u a t hu (by rw [hnp]; exact hside.1) hpu)
      have h1 := hp.1.2 s m u hu (by rw [hnp]; exact hside.1)
      have hB : B s (replayWrites dp m) t := by rw [← hnp]; exact h1.2.1 a t hpu
      have hside_f : Side armCls t.mem (replayWrites dp m) (newEvents t (f a t)) := by
        rw [hnf, hmp]; exact hside.2
      have h2 := hfa.1.2 s (replayWrites dp m) t hB hside_f
      refine ⟨⟨?_, ?_⟩, ?_, fun hid => h2.2.2 (by have := h1.2.2 hid; rw [hpu] at this; exact this)⟩
      · rw [hntot]
        exact clsTouchesEl0_append (by rw [← hnp]; exact h1.1.1) (by rw [← hnf]; exact h2.1.1)
      · rw [hntot]
        exact ttwWritesInWalk_append (by rw [← hnp]; exact h1.1.2) (by rw [← hnf]; exact h2.1.2)
      · intro b v hv
        rw [hntot, replayWrites_append]
        rw [← hnf]
        exact h2.2.1 b v hv
  · obtain ⟨dp, hep, hmp⟩ := hp.1.1 u
    have hnp : newEvents u (p u) = dp := newEvents_of hep
    cases hpu : p u with
    | error e t =>
      rw [bind_err hpu] at hside he ⊢
      cases he
      have h1 := hp.2 s m u hu (by rw [hpu]; exact hside) _ _ hpu hse
      rw [hpu] at h1
      exact h1
    | ok a t =>
      rw [bind_ok hpu] at hside he ⊢
      rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
      obtain ⟨df, hef, hmf⟩ := hmrf a t
      have htot : (finSt (f a t)).events.toList = u.events.toList ++ (dp ++ df) := by
        rw [hef, hep, List.append_assoc]
      have hntot : newEvents u (f a t) = dp ++ df := newEvents_of htot
      have hnf : newEvents t (f a t) = df := newEvents_of hef
      rw [hntot, side_append] at hside
      have hfa := hf a (hR s m u a t hu (by rw [hnp]; exact hside.1) hpu)
      have h1 := hp.1.2 s m u hu (by rw [hnp]; exact hside.1)
      have hB : B s (replayWrites dp m) t := by rw [← hnp]; exact h1.2.1 a t hpu
      have hside_f : Side armCls t.mem (replayWrites dp m) (newEvents t (f a t)) := by
        rw [hnf, hmp]; exact hside.2
      have h2 := hfa.2 s (replayWrites dp m) t hB hside_f e' t' he hse
      rw [hntot, replayWrites_append, ← hnf]
      exact h2

theorem origS_bind {E A C : OPred} (B : OPred) {α β : Type} (p : M α) (f : α → M β)
    (hp : OrigS E A B p) (hf : ∀ a, OrigS E B C (f a)) : OrigS E A C (p >>= f) :=
  origS_bind_gen B p f (fun _ => True) hp (fun a => (hf a).1.1) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun a _ => hf a)

/-- `p >>= f` with a postcondition `Q` of `p`'s values from `A`. -/
theorem origS_bind_post {E A C : OPred} (B : OPred) {α β : Type} (p : M α) (f : α → M β)
    (Q : α → Prop)
    (hq : ∀ s m u a t, A s m u → Side armCls u.mem m (newEvents u (p u)) → p u = .ok a t → Q a)
    (hp : OrigS E A B p)
    (hmrf : ∀ a, MemReify (f a)) (hf : ∀ a, Q a → OrigS E B C (f a)) : OrigS E A C (p >>= f) :=
  origS_bind_gen B p f Q hp hmrf hq hf

/-- The `OSee` half of `p >>= k` from `Orig A B p` with a postcondition `Q`, `OSee E A p` and
`OSee E B (k a)` at the values `Q a`. -/
theorem osee_bind_post {E A B : OPred} {α β : Type} (p : M α) (k : α → M β) (Q : α → Prop)
    (hpO : Orig A B p) (hpS : OSee E A p) (hmrk : ∀ a, MemReify (k a))
    (hq : ∀ s m u a t, A s m u → Side armCls u.mem m (newEvents u (p u)) → p u = .ok a t → Q a)
    (hk : ∀ a, Q a → OSee E B (k a)) : OSee E A (p >>= k) := by
  intro s m u hu hside e' t' he hse
  obtain ⟨dp, hep, hmp⟩ := hpO.1 u
  have hnp : newEvents u (p u) = dp := newEvents_of hep
  cases hpu : p u with
  | error e t =>
    rw [bind_err hpu] at hside he ⊢
    cases he
    have h1 := hpS s m u hu (by rw [hpu]; exact hside) _ _ hpu hse
    rw [hpu] at h1
    exact h1
  | ok a t =>
    rw [bind_ok hpu] at hside he ⊢
    rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
    obtain ⟨df, hef, hmf⟩ := hmrk a t
    have htot : (finSt (k a t)).events.toList = u.events.toList ++ (dp ++ df) := by
      rw [hef, hep, List.append_assoc]
    have hntot : newEvents u (k a t) = dp ++ df := newEvents_of htot
    have hnf : newEvents t (k a t) = df := newEvents_of hef
    rw [hntot, side_append] at hside
    have h1 := hpO.2 s m u hu (by rw [hnp]; exact hside.1)
    have hB : B s (replayWrites dp m) t := by rw [← hnp]; exact h1.2.1 a t hpu
    have hside_f : Side armCls t.mem (replayWrites dp m) (newEvents t (k a t)) := by
      rw [hnf, hmp]; exact hside.2
    have h2 := hk a (hq s m u a t hu (by rw [hnp]; exact hside.1) hpu) s (replayWrites dp m) t hB
      hside_f e' t' he hse
    rw [hntot, replayWrites_append, ← hnf]
    exact h2

/-- Lift a specialized `Orig` bind rule (`Orig A C (p >>= k)`, e.g. a feature read followed by
`k`) to `OrigS`: `p` raises no SEE error, `Q` holds of its values from `A`, and the continuation
keeps `OSee` from `B` at those values. -/
theorem origS_of_orig_bind {E A B C : OPred} {α β : Type} (p : M α) (k : α → M β) (Q : α → Prop)
    (hO : Orig A C (p >>= k)) (hpO : Orig A B p) (hpN : NoSEE p) (hmrk : ∀ a, MemReify (k a))
    (hq : ∀ s m u a t, A s m u → Side armCls u.mem m (newEvents u (p u)) → p u = .ok a t → Q a)
    (hk : ∀ a, Q a → OSee E B (k a)) : OrigS E A C (p >>= k) :=
  ⟨hO, osee_bind_post p k Q hpO (osee_of_nosee hpN) hmrk hq hk⟩

/-- For an error of `p` from `A`, the handler's start predicate: `OTT` for a non-SEE error (`p`
keeps `Idle`), `E` for an SEE one (`OSee`). -/
theorem origS_handler_start {E A B : OPred} {α : Type} (hA : OImp A OTT) (p : M α)
    (h : Sail.Error ArmFull.exception → M α) (hp : OrigS E A B p)
    (hh : ∀ e, EL0.seeErr e = false → OrigS E OTT B (h e))
    (hhS : ∀ e, EL0.seeErr e = true → OrigS E E B (h e))
    (s : State) (m : Mem) (u : State) (hu : A s m u) (e : Sail.Error ArmFull.exception) (t : St)
    (hpu : p u = .error e t) (hs : Side armCls u.mem m (newEvents u (p u))) :
    ∃ H : OPred, OrigS E H B (h e) ∧ H s (replayWrites (newEvents u (p u)) m) t := by
  cases hse : EL0.seeErr e
  · refine ⟨OTT, hh e hse, ?_⟩
    have h1 := (hp.1.2 s m u hu hs).2.2 (hA s m u hu)
    rw [hpu] at h1
    exact h1
  · exact ⟨E, hhS e hse, hp.2 s m u hu hs e t hpu hse⟩

theorem origS_tryCatch {E A B : OPred} {α : Type} (hA : OImp A OTT) (p : M α)
    (h : Sail.Error ArmFull.exception → M α) (hp : OrigS E A B p)
    (hh : ∀ e, EL0.seeErr e = false → OrigS E OTT B (h e))
    (hhS : ∀ e, EL0.seeErr e = true → OrigS E E B (h e)) :
    OrigS E A B (EStateM.tryCatch p h) := by
  have hmr : ∀ e, MemReify (h e) := fun e => by
    cases hs : EL0.seeErr e
    · exact (hh e hs).1.1
    · exact (hhS e hs).1.1
  refine ⟨⟨mr_tryCatch p h hp.1.1 hmr, fun s m u hu hside => ?_⟩,
    fun s m u hu hside e' t' he hse => ?_⟩
  · obtain ⟨dp, hep, hmp⟩ := hp.1.1 u
    have hnp : newEvents u (p u) = dp := newEvents_of hep
    cases hpu : p u with
    | ok a t =>
      have htc : EStateM.tryCatch p h u = .ok a t := by simp only [EStateM.tryCatch, hpu]
      rw [htc] at hside ⊢
      have h1 := hp.1.2 s m u hu (by rw [hpu]; exact hside)
      rw [hpu] at h1
      exact h1
    | error e t =>
      have htc : EStateM.tryCatch p h u = h e t := by simp only [EStateM.tryCatch, hpu]; rfl
      rw [htc] at hside ⊢
      rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
      obtain ⟨dh, heh, _⟩ := hmr e t
      have htot : (finSt (h e t)).events.toList = u.events.toList ++ (dp ++ dh) := by
        rw [heh, hep, List.append_assoc]
      have hntot : newEvents u (h e t) = dp ++ dh := newEvents_of htot
      have hnh : newEvents t (h e t) = dh := newEvents_of heh
      rw [hntot, side_append] at hside
      have hs1 : Side armCls u.mem m (newEvents u (p u)) := by rw [hnp]; exact hside.1
      have h1 := hp.1.2 s m u hu hs1
      obtain ⟨H, hH, hHt⟩ := origS_handler_start hA p h hp hh hhS s m u hu e t hpu hs1
      rw [hnp] at hHt
      have hside_h : Side armCls t.mem (replayWrites dp m) (newEvents t (h e t)) := by
        rw [hnh, hmp]; exact hside.2
      have h2 := hH.1.2 s (replayWrites dp m) t hHt hside_h
      refine ⟨⟨?_, ?_⟩, ?_, fun hid => h2.2.2 (by have := h1.2.2 hid; rw [hpu] at this; exact this)⟩
      · rw [hntot]
        exact clsTouchesEl0_append (by rw [← hnp]; exact h1.1.1) (by rw [← hnh]; exact h2.1.1)
      · rw [hntot]
        exact ttwWritesInWalk_append (by rw [← hnp]; exact h1.1.2) (by rw [← hnh]; exact h2.1.2)
      · intro b v hv
        rw [hntot, replayWrites_append]
        rw [← hnh]
        exact h2.2.1 b v hv
  · obtain ⟨dp, hep, hmp⟩ := hp.1.1 u
    have hnp : newEvents u (p u) = dp := newEvents_of hep
    cases hpu : p u with
    | ok a t =>
      have htc : EStateM.tryCatch p h u = .ok a t := by simp only [EStateM.tryCatch, hpu]
      rw [htc] at he; cases he
    | error e t =>
      have htc : EStateM.tryCatch p h u = h e t := by simp only [EStateM.tryCatch, hpu]; rfl
      rw [htc] at hside he ⊢
      rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
      obtain ⟨dh, heh, _⟩ := hmr e t
      have htot : (finSt (h e t)).events.toList = u.events.toList ++ (dp ++ dh) := by
        rw [heh, hep, List.append_assoc]
      have hntot : newEvents u (h e t) = dp ++ dh := newEvents_of htot
      have hnh : newEvents t (h e t) = dh := newEvents_of heh
      rw [hntot, side_append] at hside
      have hs1 : Side armCls u.mem m (newEvents u (p u)) := by rw [hnp]; exact hside.1
      obtain ⟨H, hH, hHt⟩ := origS_handler_start hA p h hp hh hhS s m u hu e t hpu hs1
      rw [hnp] at hHt
      have hside_h : Side armCls t.mem (replayWrites dp m) (newEvents t (h e t)) := by
        rw [hnh, hmp]; exact hside.2
      have h2 := hH.2 s (replayWrites dp m) t hHt hside_h e' t' he hse
      rw [hntot, replayWrites_append, ← hnh]
      exact h2

/-- `ArmFull.sailTryCatch`: the handler on a user exception `u`, from `OTT` when `u` is not SEE
and from `E` when it is; other errors are rethrown. -/
theorem origS_sailTryCatch {E A B : OPred} {α : Type} (hA : OImp A OTT) (p : M α)
    (h : ArmFull.exception → M α) (hp : OrigS E A B p)
    (hg : ∀ u, ArmFull.Functions.IsSEE u = false → OrigS E OTT B (h u))
    (hgS : ∀ u, ArmFull.Functions.IsSEE u = true → OrigS E E B (h u)) :
    OrigS E A B (ArmFull.sailTryCatch p h) := by
  unfold ArmFull.sailTryCatch Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch
  refine origS_tryCatch hA p _ hp (fun x hx => ?_) (fun x hx => ?_)
  · cases x with
    | User u => exact hg u hx
    | _ => exact origS_throw _ (othrowOK_N _ _ _ hx)
  · cases x with
    | User u => exact hgS u hx
    | _ => exact origS_throwAllE _

/-! ## `PreSailME`/`SailME` runs: a rethrown error is not SEE (`EL0.NI`) -/

theorem origS_runME_ni {E A B : OPred} {α : Type}
    (m : PreSailME ArmFull.Regs oracleChoiceSource ArmFull.exception α α)
    (hm : OrigS E A B m.run) (hni : EL0.NI m.run) (hB : ORS B B) :
    OrigS E A B (Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run m) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  refine origS_bind_post B _ _ (fun r => ∀ e, r = .error (.inl e) → EL0.seeErr e = false)
    (fun _ _ u r t _ _ h e he => by subst he; exact hni u e t h) hm (fun r => ?_) (fun r hr => ?_)
  · rcases r with (e | e) | e
    · exact mr_throw _
    · exact (orig_pure (A := B) (B := B) _ hB).1
    · exact (orig_pure (A := B) (B := B) _ hB).1
  · rcases r with (e | e) | e
    · exact origS_throw _ (othrowOK_N _ _ _ (hr e rfl))
    · exact origS_pure _ hB
    · exact origS_pure _ hB

theorem origS_runSME_ni {E A B : OPred} {α : Type} (m : ArmFull.SailME α α)
    (hm : OrigS E A B (ExceptT.run m)) (hni : EL0.NI (ExceptT.run m)) (hB : ORS B B) :
    OrigS E A B (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run
  exact origS_runME_ni m hm hni hB

/-! ## `ClosedCore` instances (the generic lemmas of `EL0/Closure.lean`) -/

/-- At the entry predicate (every throw allowed). -/
theorem origSClosedE (E : OPred) (hE : ORS E E) : EL0.ClosedCore (@OrigS E E E) where
  pure := fun a => origS_pure a hE
  bind := fun p f hp hf => origS_bind E p f hp hf
  throw := fun e _ => origS_throwAllE e
  chooseAt := fun q l => origS_chooseAt q l hE

/-- From `OTT` (a throw must be non-SEE). -/
theorem origSClosedT (E : OPred) : EL0.ClosedCore (@OrigS E OTT OTT) where
  pure := fun a => origS_pure a ors_TT
  bind := fun p f hp hf => origS_bind OTT p f hp hf
  throw := fun e he => origS_throw e (othrowOK_N _ _ e he)
  chooseAt := fun q l => origS_chooseAt q l ors_TT

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
