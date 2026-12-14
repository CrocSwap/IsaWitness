/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.Retry
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Reusable AArch64-at-EL0 preservation contract (`KeepsA64EL0`) and tactic combinators
for `hDec at EL0`, with syntactic EL0 branch pruning and `AArch64_TakeException` pre-seeded. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false

def A64EL0OK {α : Type} (r : EStateM.Result (Sail.Error exception) State α) : Prop :=
  match r with
  | .ok _ t => AtEL0 t ∧ t.regs.PSTATE.nRW = 0#1
  | .error (.User e) t =>
      (t.regs.PSTATE.EL = 0#2 ∨ e = .Error_ExceptionTaken ()) ∧ BttNotReset t.regs
  | .error _ t => BttNotReset t.regs

def KeepsA64EL0 {α : Type} (m : SailM α) : Prop :=
  ∀ s, AtEL0 s → s.regs.PSTATE.nRW = 0#1 → A64EL0OK (m s)

theorem keepsBtt_of_a64EL0 {α : Type} {m : SailM α} {s : State}
    (h : KeepsA64EL0 m) (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1) : KeepsBtt m s := by
  intro _
  have hr := h s h0 hn
  cases ox : m s with
  | ok _ _ =>
    rw [ox] at hr
    simpa only [ox, stateOf, A64EL0OK] using hr.1.2
  | error e _ =>
    rw [ox] at hr
    cases e with
    | User _ => simpa only [ox, stateOf, A64EL0OK] using hr.2
    | _ => simpa only [ox, stateOf, A64EL0OK] using hr

theorem resultOK_of_a64EL0_noME {α : Type} {m : SailM α} {s : State}
    (h : KeepsA64EL0 m) (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1)
    (noME : NoME m s) : ResultOK (m s) := by
  have hr := h s h0 hn
  cases ox : m s with
  | ok _ _ =>
    rw [ox] at hr
    exact hr.1
  | error e t =>
    cases e with
    | User u =>
      rw [ox] at hr
      exact ⟨hr.1.imp id (fun he => congrArg Sail.Error.User he), hr.2⟩
    | _ =>
      rcases (noME_iff.1 noME) _ t ox with ⟨_, he⟩
      cases he

theorem keepsBtt_of_a64EL0_stepReady {α : Type} {m : SailM α} {s : State}
    (h : KeepsA64EL0 m) (ready : StepReady s) : KeepsBtt m s :=
  keepsBtt_of_a64EL0 h ⟨ready.user.el0, ready.btt⟩ ready.user.aarch64

theorem resultOK_of_a64EL0_stepReady {α : Type} {m : SailM α} {s : State}
    (h : KeepsA64EL0 m) (ready : StepReady s) (noME : NoME m s) : ResultOK (m s) :=
  resultOK_of_a64EL0_noME h ⟨ready.user.el0, ready.btt⟩ ready.user.aarch64 noME

theorem ka_pure {α : Type} (a : α) : KeepsA64EL0 (pure a) := fun _ h0 hn => ⟨h0, hn⟩

theorem ka_bind {α β : Type} {x : SailM α} {k : α → SailM β}
    (hx : KeepsA64EL0 x) (hk : ∀ a, KeepsA64EL0 (k a)) : KeepsA64EL0 (x >>= k) := by
  intro s h0 hn
  have h1 := hx s h0 hn
  change A64EL0OK (EStateM.bind x k s)
  cases ox : x s with
  | ok a t => rw [ox] at h1; simpa only [EStateM.bind, ox] using hk a t h1.1 h1.2
  | error e t => rw [ox] at h1; cases e <;> simpa only [EStateM.bind, ox, A64EL0OK] using h1

theorem ka_readPState_bind {α : Type} (k : ProcState → SailM α)
    (hk : ∀ p, p.EL = 0#2 → p.nRW = 0#1 → KeepsA64EL0 (k p)) :
    KeepsA64EL0 (readReg Register.PSTATE >>= k) :=
  fun s h0 hn => hk s.regs.PSTATE h0.1 hn s h0 hn

theorem ka_read {α : Type} (r : RegisterRef Regs α) : KeepsA64EL0 (readReg r : SailM α) :=
  fun _ h0 hn => ⟨h0, hn⟩

theorem ka_write {α : Type} (r : RegisterRef Regs α) (v : α)
    (hel : ∀ regs, (r.set v regs).PSTATE.EL = regs.PSTATE.EL)
    (hbtt : ∀ regs, (r.set v regs).Branchtypetaken = regs.Branchtypetaken)
    (hnrw : ∀ regs, (r.set v regs).PSTATE.nRW = regs.PSTATE.nRW) :
    KeepsA64EL0 (writeReg r v : SailM PUnit) := by
  intro s h0 hn
  change AtEL0 { s with regs := r.set v s.regs } ∧ (r.set v s.regs).PSTATE.nRW = 0#1
  exact ⟨⟨by rw [hel]; exact h0.1, by unfold BttNotReset; rw [hbtt]; exact h0.2⟩,
    by rw [hnrw]; exact hn⟩

theorem ka_writePState (v : ProcState) (hel : v.EL = 0#2) (hn : v.nRW = 0#1) :
    KeepsA64EL0 (writeReg Register.PSTATE v : SailM PUnit) := fun _ h0 _ => ⟨⟨hel, h0.2⟩, hn⟩

theorem ka_hint (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    KeepsA64EL0 (Hint_Branch b) := fun _ h0 hn => ⟨⟨h0.1, hb⟩, hn⟩

theorem ka_throwUser {α : Type} (e : exception) : KeepsA64EL0 (ArmFull.sailThrow e : SailM α) :=
  fun _ h0 _ => ⟨Or.inl h0.1, h0.2⟩

theorem ka_throwNonUser {α : Type} (e : Sail.Error exception)
    (h : ∀ u, e ≠ .User u) : KeepsA64EL0 (throw e : SailM α) := by
  intro s h0 _
  cases e with
  | User u => exact False.elim (h u rfl)
  | _ => exact h0.2

theorem ka_occLabel (site : Nat) : KeepsA64EL0 (ArmFull.occLabel site : SailM ChoiceLabel) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_occLabel_pre (site : Nat) : KeepsA64EL0 (PreSail.occLabel site : SailM ChoiceLabel) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_logEvent (ev : Event) : KeepsA64EL0 (PreSail.logEvent ev : SailM Unit) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_chooseAt (q : Primitive) (l : ChoiceLabel) : KeepsA64EL0
    (PreSail.chooseAt q l : SailM q.reflect) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_undefBV (l : ChoiceLabel) (n : Nat) : KeepsA64EL0
    (ArmFull.undefined_bitvector_at l n : SailM (BitVec n)) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_undefBV_pre (l : ChoiceLabel) (n : Nat) : KeepsA64EL0
    (PreSail.undefined_bitvector_at l n : SailM (BitVec n)) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_undefBool (l : ChoiceLabel) (u : Unit) : KeepsA64EL0
    (ArmFull.undefined_bool_at l u : SailM Bool) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_undefBool_pre (l : ChoiceLabel) (u : Unit) : KeepsA64EL0
    (PreSail.undefined_bool_at l u : SailM Bool) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_undefInt (l : ChoiceLabel) (u : Unit) : KeepsA64EL0
    (ArmFull.undefined_int_at l u : SailM Int) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_undefInt_pre (l : ChoiceLabel) (u : Unit) : KeepsA64EL0
    (PreSail.undefined_int_at l u : SailM Int) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_undefNat (l : ChoiceLabel) (u : Unit) : KeepsA64EL0
    (ArmFull.undefined_nat_at l u : SailM Nat) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_undefNat_pre (l : ChoiceLabel) (u : Unit) : KeepsA64EL0
    (PreSail.undefined_nat_at l u : SailM Nat) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_writeByte (addr : Nat) (v : BitVec 8) : KeepsA64EL0
    (PreSail.writeByte addr v : SailM PUnit) :=
  fun _ h0 hn => ⟨h0, hn⟩
theorem ka_assert (g : Bool) (m : String) : KeepsA64EL0 (ArmFull.assert g m) := by
  intro s h0 hn
  cases g
  · simpa only [ArmFull.assert, PreSail.assert, Bool.false_eq_true, ite_false, throw, throwThe,
      MonadExcept.throw, MonadExceptOf.throw, EStateM.throw, A64EL0OK] using h0.2
  · exact ⟨h0, hn⟩
theorem ka_pick {α : Type} (l : ChoiceLabel) (vs : List α) : KeepsA64EL0
    (ArmFull.internal_pick_at l vs : SailM α) := by
  cases vs with
  | nil => intro s h0 _; exact h0.2
  | cons hd tl =>
    show KeepsA64EL0 (PreSail.chooseAt (.fin tl.length) l >>= fun i => pure ((hd :: tl).get i))
    exact ka_bind (ka_chooseAt _ _) fun _ => ka_pure _
theorem ka_pick_pre {α : Type} (l : ChoiceLabel) (vs : List α) : KeepsA64EL0
    (PreSail.internal_pick_at l vs : SailM α) :=
  ka_pick l vs
theorem ka_range (l : ChoiceLabel) (lo hi : Int) : KeepsA64EL0
    (ArmFull.undefined_range_at l lo hi : SailM Int) :=
  by
  intro s h0 hn
  unfold ArmFull.undefined_range_at PreSail.undefined_range_at
  split
  · exact ka_bind (ka_chooseAt _ _) (fun _ => ka_pure _) s h0 hn
  · exact h0.2
theorem ka_range_pre (l : ChoiceLabel) (lo hi : Int) : KeepsA64EL0
    (PreSail.undefined_range_at l lo hi : SailM Int) :=
  ka_range l lo hi
theorem ka_ite_true {α : Type} {c : Bool} {a b : SailM α} (hc : c = true) (ha : KeepsA64EL0 a) :
    KeepsA64EL0 (if c = true then a else b) := by simpa only [hc, ite_true] using ha
theorem ka_ite_false {α : Type} {c : Bool} {a b : SailM α} (hc : c = false) (hb : KeepsA64EL0 b) :
    KeepsA64EL0 (if c = true then a else b) :=
      by simpa only [hc, Bool.false_eq_true, ite_false] using hb
theorem ka_ite {α : Type} {p : Prop} {inst : Decidable p} {a b : SailM α}
    (ha : p → KeepsA64EL0 a) (hb : ¬ p → KeepsA64EL0 b) : KeepsA64EL0 (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h
theorem ka_dite {α : Type} {p : Prop} {inst : Decidable p} {a : p → SailM α} {b : ¬ p → SailM α}
    (ha : ∀ h, KeepsA64EL0 (a h)) (hb : ∀ h, KeepsA64EL0 (b h)) : KeepsA64EL0 (@dite _ p inst a b)
        :=
      by
  cases inst with
  | isTrue h => simpa only [dite_eq_left h] using ha h
  | isFalse h => simpa only [dite_eq_right h] using hb h
theorem ka_map {α β : Type} (f : α → β) (m : SailM α) (hm : KeepsA64EL0 m) : KeepsA64EL0
    (f <$> m) :=
  ka_bind hm (fun a => ka_pure (f a))
theorem ka_cast {γ β : Type} {a b : γ} (m : SailM β) (h : b = a) (hm : KeepsA64EL0 m) :
    KeepsA64EL0 (@Eq.ndrec_symm γ a (fun _ => SailM β) m b h) := by cases h; exact hm
theorem ka_forM {σ : Type} (xs : List σ) (f : σ → SailM PUnit) (hf : ∀ x, KeepsA64EL0 (f x)) :
    KeepsA64EL0 (xs.forM f) := by
  induction xs with
  | nil => exact ka_pure _
  | cons x xs ih => exact ka_bind (hf x) (fun _ => ih)
theorem ka_forIn {σ β : Type} (xs : List σ) (init : β) (f : σ → β → SailM (ForInStep β))
    (hf : ∀ x b, KeepsA64EL0 (f x b)) : KeepsA64EL0 (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact ka_pure _
  | cons x xs ih =>
    simp only [List.forIn_cons]
    exact ka_bind (hf x init) fun r => by
      cases r with
      | done _ => exact ka_pure _
      | yield _ => exact ih _
theorem ka_while {σ : Type} (fuel : Nat) (cond : σ → SailM Bool) (init : σ) (body : σ → SailM σ)
    (hc : ∀ x, KeepsA64EL0 (cond x)) (hb : ∀ x, KeepsA64EL0 (body x)) :
    KeepsA64EL0 (sailWhileFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    intro s h0 _
    simpa only [sailWhileFuelM, loopFuelExhausted, monadLift, MonadLiftT.monadLift,
                MonadLift.monadLift,
      throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, EStateM.throw, A64EL0OK] using h0.2
  | succ n ih =>
    unfold sailWhileFuelM
    exact ka_bind (hc init) fun b => by
      cases b
      · exact ka_pure init
      · exact ka_bind (hb init) fun next => ih next
theorem ka_intLoop {β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i h v, KeepsA64EL0 (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    KeepsA64EL0 (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left mem]
    exact ka_bind (hb idx mem v) fun r => by
      cases r with
      | done _ => exact ka_pure _
      | yield _ => exact ih _
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right out]
    exact ka_pure _
theorem ka_intForIn {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (hb : ∀ i v, KeepsA64EL0 (body i v)) :
    KeepsA64EL0 (forIn range init body) :=
  ka_intLoop range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

def A64EL0MERes {ε α : Type}
    (r : EStateM.Result (Sail.Error exception) State (Except (Sail.Error exception ⊕ ε) α)) :
        Prop :=
  match r with
  | .ok (.error (.inl (.User e))) t => (t.regs.PSTATE.EL = 0#2 ∨ e = .Error_ExceptionTaken ()) ∧
      BttNotReset t.regs
  | .ok (.error (.inl _)) t => BttNotReset t.regs
  | .ok _ t => AtEL0 t ∧ t.regs.PSTATE.nRW = 0#1
  | .error (.User e) t => (t.regs.PSTATE.EL = 0#2 ∨ e = .Error_ExceptionTaken ()) ∧ BttNotReset
      t.regs
  | .error _ t => BttNotReset t.regs

def KeepsA64EL0ME {ε α : Type} (action : SailME ε α) : Prop :=
  ∀ s, AtEL0 s → s.regs.PSTATE.nRW = 0#1 → A64EL0MERes (action s)

theorem ka_pureME {ε α : Type} (a : α) : KeepsA64EL0ME
    (pure a : SailME ε α) := fun _ h0 hn => ⟨h0, hn⟩
theorem ka_bindME_undef {ε β : Type} {x : SailM Unit} {k : Unit → SailME ε β}
    (hx : ∀ s, s.regs.PSTATE.EL = 0#2 → x s = .error (.User (.Error_Undefined ())) s) :
    KeepsA64EL0ME ((liftM x : SailME ε Unit) >>= k) := by
  intro s h0 _
  change A64EL0MERes (EStateM.bind (EStateM.bind x (fun a => pure (Except.ok a)))
                      (ExceptT.bindCont k) s)
  simp only [EStateM.bind, hx s h0.1, A64EL0MERes]
  exact ⟨Or.inl h0.1, h0.2⟩

theorem ka_throwUserME {ε α : Type} (e : exception) :
    KeepsA64EL0ME (ArmFull.sailThrow e : SailME ε α) := by
  intro s h0 _
  simpa only [ArmFull.sailThrow, PreSail.sailThrow, throw, throwThe, MonadExcept.throw,
    MonadExceptOf.throw, EStateM.throw, ExceptT.mk, pure, EStateM.pure, A64EL0MERes]
        using And.intro (Or.inl h0.1) h0.2
theorem ka_throwME {ε α : Type} (e : ε) : KeepsA64EL0ME
    (SailME.throw e : SailME ε α) := fun _ h0 hn => ⟨h0, hn⟩
theorem ka_bindME {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β}
    (hx : KeepsA64EL0ME x) (hk : ∀ a, KeepsA64EL0ME (k a)) : KeepsA64EL0ME (x >>= k) := by
  intro s h0 hn
  have h1 := hx s h0 hn
  change A64EL0MERes (EStateM.bind x (ExceptT.bindCont k) s)
  cases ox : x s with
  | ok res t =>
    rw [ox] at h1
    cases res with
    | error err =>
      cases err with
      | inl e => cases e <;> simpa only
          [EStateM.bind, ox, ExceptT.bindCont, pure, EStateM.pure, A64EL0MERes] using h1
      | inr v => simpa only [EStateM.bind, ox, ExceptT.bindCont, pure, EStateM.pure,
                             A64EL0MERes] using h1
    | ok a => simpa only [EStateM.bind, ox, ExceptT.bindCont] using hk a t h1.1 h1.2
  | error e t =>
    rw [ox] at h1
    cases e <;> simpa only [EStateM.bind, ox, A64EL0MERes] using h1
theorem ka_liftME {ε α : Type} (x : SailM α) (hx : KeepsA64EL0 x) : KeepsA64EL0ME
    (liftM x : SailME ε α) := by
  intro s h0 hn
  have h1 := hx s h0 hn
  change A64EL0MERes (EStateM.bind x (fun a => pure (Except.ok a)) s)
  cases ox : x s with
  | ok a t => rw [ox] at h1; simpa only
      [EStateM.bind, ox, pure, EStateM.pure, A64EL0MERes, A64EL0OK] using h1
  | error e t => rw [ox] at h1; cases e <;> simpa only [EStateM.bind, ox, A64EL0MERes, A64EL0OK]
      using h1
theorem ka_iteME {ε α : Type} {p : Prop} {inst : Decidable p} {a b : SailME ε α}
    (ha : p → KeepsA64EL0ME a) (hb : ¬ p → KeepsA64EL0ME b) : KeepsA64EL0ME (@ite _ p inst a b) :=
      by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h
theorem ka_diteME {ε α : Type} {p : Prop} {inst : Decidable p} {a : p → SailME ε α}
    {b : ¬ p → SailME ε α}
    (ha : ∀ h, KeepsA64EL0ME (a h)) (hb : ∀ h, KeepsA64EL0ME (b h)) : KeepsA64EL0ME
        (@dite _ p inst a b) :=
      by
  cases inst with
  | isTrue h => simpa only [dite_eq_left h] using ha h
  | isFalse h => simpa only [dite_eq_right h] using hb h
theorem ka_castME {ε γ β : Type} {a b : γ} (m : SailME ε β) (h : b = a) (hm : KeepsA64EL0ME m) :
    KeepsA64EL0ME (@Eq.ndrec_symm γ a (fun _ => SailME ε β) m b h) := by cases h; exact hm
theorem ka_whileME {ε σ : Type} (fuel : Nat) (cond : σ → SailME ε Bool) (init : σ)
    (body : σ → SailME ε σ)
    (hc : ∀ x, KeepsA64EL0ME (cond x)) (hb : ∀ x, KeepsA64EL0ME (body x)) :
    KeepsA64EL0ME (sailWhileFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero =>
    intro s h0 _
    simpa only [sailWhileFuelM, loopFuelExhausted, monadLift, MonadLiftT.monadLift,
                MonadLift.monadLift,
      ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, throw, throwThe,
          MonadExcept.throw,
      MonadExceptOf.throw, EStateM.throw, pure, EStateM.pure, A64EL0MERes] using h0.2
  | succ n ih =>
    unfold sailWhileFuelM
    exact ka_bindME (hc init) fun b => by
      cases b
      · exact ka_pureME init
      · exact ka_bindME (hb init) fun next => ih next
theorem ka_mapME {ε α β : Type} (f : α → β) (m : SailME ε α) (hm : KeepsA64EL0ME m) :
    KeepsA64EL0ME (f <$> m) := ka_bindME hm (fun a => ka_pureME (f a))
theorem ka_intLoopME {ε β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailME ε (ForInStep β))
    (hb : ∀ i h v, KeepsA64EL0ME (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    KeepsA64EL0ME (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left mem]
    exact ka_bindME (hb idx mem v) fun r => by
      cases r with
      | done _ => exact ka_pureME _
      | yield _ => exact ih _
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right out]
    exact ka_pureME _
theorem ka_intForInME {ε β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailME ε (ForInStep β)) (hb : ∀ i v, KeepsA64EL0ME (body i v)) :
    KeepsA64EL0ME (forIn range init body) :=
  ka_intLoopME range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)
theorem ka_runSME {α : Type} (action : SailME α α) (h : KeepsA64EL0ME action) :
    KeepsA64EL0 (SailME.run action) := by
  intro s h0 hn
  have hr := h s h0 hn
  change A64EL0OK (PreSail.PreSailME.run action s)
  unfold PreSail.PreSailME.run
  change A64EL0OK (EStateM.bind action _ s)
  cases ox : action s with
  | ok res t =>
    rw [ox] at hr
    rcases res with (err | v) | v
    · cases err with
      | User e =>
        simpa only [EStateM.bind, ox, sailThrow, PreSail.sailThrow, throw, throwThe,
          MonadExcept.throw, MonadExceptOf.throw, EStateM.throw, A64EL0OK, A64EL0MERes] using hr
      | _ =>
        simpa only [EStateM.bind, ox, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw,
          EStateM.throw, A64EL0OK, A64EL0MERes] using hr
    · simpa only [EStateM.bind, ox, pure, EStateM.pure, A64EL0OK, A64EL0MERes] using hr
    · simpa only [EStateM.bind, ox, pure, EStateM.pure, A64EL0OK, A64EL0MERes] using hr
  | error e t =>
    rw [ox] at hr
    cases e <;> simpa only [EStateM.bind, ox, A64EL0OK, A64EL0MERes] using hr

theorem ka_takeException (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    KeepsA64EL0 (AArch64_TakeException el rec ret off) := by
  intro s h0 hn
  cases ox : AArch64_TakeException el rec ret off s with
  | ok v t => exact False.elim (takeException_noOk el rec ret off s v t ox)
  | error e t =>
    cases e with
    | User u =>
      obtain ⟨he, hbt⟩ := takeException_user_eq el rec ret off s u t h0.2 hn ox
      exact ⟨Or.inr he, hbt⟩
    | _ =>
      have hb := takeException_btt_a64 el rec ret off s h0.2 hn h0.2
      rw [ox] at hb
      exact hb

namespace KAAuto
theorem AArch64_TakeException : ∀ el rec ret off, KeepsA64EL0
    (ArmFull.Functions.AArch64_TakeException el rec ret off) :=
  ka_takeException
end KAAuto

open Lean Elab Tactic in
elab "ev_ka_read_pstate_bind" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.getAppFn.isConstOf ``KeepsA64EL0 do failure
  let some m := t.getAppArgs.back? | failure
  let m := m.consumeMData
  unless m.getAppFn.isConstOf ``Bind.bind do failure
  let args := m.getAppArgs
  let some lhs := args[4]? | failure
  let lhs := lhs.consumeMData
  let lhsFn := lhs.getAppFn.consumeMData
  unless lhsFn.isConstOf ``ArmFull.readReg || lhsFn.isConstOf
      ``Sail.ConcurrencyInterfaceV1.PreSail.readReg do failure
  unless lhs.getAppArgs.any (fun a => a.consumeMData.isConstOf ``ArmFull.Register.PSTATE) do failure
  evalTactic (← `(tactic| refine ka_readPState_bind _ (fun _ _ _ => ?_)))

open Lean Elab Tactic in
elab "ka_prune_ite" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some m := t.getAppArgs.back? | failure
  let m := m.consumeMData
  unless m.getAppFn.isConstOf ``ite do failure
  let some cond := m.getAppArgs[1]? | failure
  let hasEL := (cond.find? fun e =>
    e.isConstOf ``ArmFull.Functions.EL0 || e.isConstOf ``ArmFull.Functions.EL1 ||
    e.isConstOf ``ArmFull.Functions.EL2 || e.isConstOf ``ArmFull.Functions.EL3 ||
    e.isConstOf ``ArmFull.ProcState.EL).isSome
  if hasEL then
    evalTactic (← `(tactic| first
      | (apply ka_ite_true; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (apply ka_ite_false; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (refine ka_ite (fun _ => ?_) (fun _ => ?_))))
  else
    evalTactic (← `(tactic| refine ka_ite (fun _ => ?_) (fun _ => ?_)))

macro "ka_step_no_unfold" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_ka_read_pstate_bind
  | (ev_head Bind.bind; refine ka_bind ?_ (fun _ => ?_))
  | (ev_head ite; ka_prune_ite)
  | (ev_head dite; refine ka_dite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact ka_pure _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ka_read _)
  | (ev_head ArmFull.readReg; exact ka_read _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
     first | exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
           | (refine ka_writePState _ ?_ ?_; (first | assumption | rfl);
              (first | assumption | rfl)))
  | (ev_head ArmFull.writeReg;
     first | exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
           | (refine ka_writePState _ ?_ ?_; (first | assumption | rfl);
              (first | assumption | rfl)))
  | (ev_head ArmFull.sailThrow; exact ka_throwUser _)
  | (ev_head ArmFull.Functions.AArch64_TakeException; exact ka_takeException _ _ _ _)
  | (ev_head ArmFull.Functions.Hint_Branch; refine ka_hint _ (by intro h; cases h))
  | (ev_head ArmFull.occLabel; exact ka_occLabel _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ka_occLabel_pre _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ka_logEvent _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ka_chooseAt _ _)
  | (ev_head ArmFull.undefined_bitvector_at; exact ka_undefBV _ _)
  | (ev_head ArmFull.undefined_bool_at; exact ka_undefBool _ _)
  | (ev_head ArmFull.undefined_int_at; exact ka_undefInt _ _)
  | (ev_head ArmFull.undefined_nat_at; exact ka_undefNat _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at; exact ka_undefBV_pre _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bool_at; exact ka_undefBool_pre _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at; exact ka_undefInt_pre _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at; exact ka_undefNat_pre _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeByte; exact ka_writeByte _ _)
  | (ev_head ArmFull.assert; exact ka_assert _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.assert; exact ka_assert _ _)
  | (ev_head MonadExcept.throw; exact ka_throwNonUser _ (fun _ h => by cases h))
  | (ev_head MonadExceptOf.throw; exact ka_throwNonUser _ (fun _ h => by cases h))
  | (ev_head EStateM.throw; exact ka_throwNonUser _ (fun _ h => by cases h))
  | (ev_head ArmFull.internal_pick_at; exact ka_pick _ _)
  | (ev_head ArmFull.undefined_range_at; exact ka_range _ _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; exact ka_pick_pre _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at; exact ka_range_pre _ _ _)
  | (ev_head Functor.map; refine ka_map _ _ ?_)
  | (ev_head Eq.ndrec_symm; refine ka_cast _ _ ?_)
  | (ev_head List.forM; refine ka_forM _ _ (fun _ => ?_))
  | (ev_head ForIn.forIn;
     first | (refine ka_intForIn _ _ _ (fun _ _ => ?_))
           | (refine ka_forIn _ _ _ (fun _ _ => ?_)))
  | (ev_head ArmFull.sailWhileFuelM; refine ka_while _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head IntRange.forIn'.loop; refine ka_intLoop _ _ (fun _ _ _ => ?_) _ _ _)
  | (ev_head ArmFull.SailME.run; refine ka_runSME _ ?_)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine ka_runSME _ ?_)
  | (ev_head Bind.bind; refine ka_bindME ?_ (fun _ => ?_))
  | (ev_head ite; refine ka_iteME (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; refine ka_diteME (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact ka_pureME _)
  | (ev_head ArmFull.SailME.throw; exact ka_throwME _)
  | (ev_head ArmFull.sailThrow; exact ka_throwUserME _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw; exact ka_throwME _)
  | (ev_head MonadLiftT.monadLift; refine ka_liftME _ ?_)
  | (ev_head MonadLift.monadLift; refine ka_liftME _ ?_)
  | (ev_head liftM; refine ka_liftME _ ?_)
  | (ev_head Eq.ndrec_symm; refine ka_castME _ _ ?_)
  | (ev_head ArmFull.sailWhileFuelM; refine ka_whileME _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine ka_mapME _ _ ?_)
  | (ev_head ForIn.forIn; refine ka_intForInME _ _ _ (fun _ _ => ?_))
  | ev_casesOn
  | ev_cases
  | ev_known_i IsaWitness.Std.UserView.Decode.KAAuto
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])
  | assumption
  | rfl
  | decide)

macro "ka_steps_no_unfold" : tactic => `(tactic| repeat' ka_step_no_unfold)

macro "ka_steps" : tactic => `(tactic| repeat' (first
  | ka_steps_no_unfold
  | (ev_unfold_head)))

open Lean Elab Command in
elab "#ka_gen " root:ident : command => do
  let script ← `(Parser.Tactic.tacticSeq| ka_steps)
  propGenRun root (mkIdent `IsaWitness.Std.UserView.Decode.KeepsA64EL0)
    (mkIdent `IsaWitness.Std.UserView.Decode.KAAuto) script 0 none

end IsaWitness.Std.UserView.Decode
end
