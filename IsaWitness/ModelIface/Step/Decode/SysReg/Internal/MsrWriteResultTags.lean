/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import Lean

public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic

noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Kit.Closure
namespace IsaWitness.Std.UserView.Decode.MsrTags
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

/-- The two architectural exceptions relevant to decoder retry and cycle SError safety. -/
def Allowed : Sail.Error exception → Prop
  | .User (.Error_See _) | .User (.Error_SError _) => False
  | _ => True

def Checked {α : Type} (p : α → Prop) : EStateM.Result (Sail.Error exception) State α → Prop
  | .ok v _ => p v
  | .error e _ => Allowed e

/-- Every run of the action avoids both excluded exception tags. -/
def Body {α : Type} (m : SailM α) : Prop := ∀ s, Checked (fun _ => True) (m s)

def EarlyValue {ε α : Type} : Except (Sail.Error exception ⊕ ε) α → Prop
  | .error (.inl e) => Allowed e
  | _ => True
def Early {ε α : Type} (m : SailME ε α) : Prop := ∀ s, Checked EarlyValue (m s)

theorem bind_keeps {α β : Type} {m : SailM α} {f : α → SailM β}
    (h : Body m) (k : ∀ v, Body (f v)) : Body (m >>= f) := by
  intro s
  cases hm : m s with
  | ok v t => simpa only [bind, EStateM.bind, hm] using k v t
  | error e t =>
    have z := h s
    simpa only [bind, EStateM.bind, hm, Checked, EarlyValue] using (show Allowed e from by simpa
      only [hm, Checked, EarlyValue] using z)

theorem pure_keeps {α : Type} (v : α) : Body (pure v : SailM α) := fun _ => trivial

theorem assert_keeps (b : Bool) (msg : String) : Body (ArmFull.assert b msg) := by
  cases b <;> exact fun _ => trivial

theorem err_keeps {α : Type} (e : Sail.Error exception) (h : Allowed e) :
    Body (EStateM.throw e : SailM α) := fun _ => h

theorem earlyBind {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β}
    (h : Early x) (n : ∀ v, Early (k v)) : Early (x >>= k) := by
  intro s
  have hx := h s
  cases o : x s with
  | error e t => simpa only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o,
    Checked, EarlyValue] using (show Allowed e from by simpa only [o, Checked, EarlyValue] using hx)
  | ok v t =>
    rw [o] at hx
    cases v with
    | ok v =>
      simpa only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o] using n v t
    | error e =>
      cases e <;> first | (solve | simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
        EStateM.bind, o, pure, EStateM.pure, Checked, EarlyValue]) | simpa only [bind,
          ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o, pure, EStateM.pure, Checked,
            EarlyValue] using hx

theorem liftEarly {ε α : Type} (x : SailM α) (h : Body x) : Early (liftM x : SailME ε α) := by
  intro s
  have hx := h s
  cases o : x s with
  | ok v t => simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
    Functor.map, EStateM.map, o, Checked, EarlyValue] <;> trivial
  | error e t => simpa only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
    Functor.map, EStateM.map, o, Checked, EarlyValue] using (show Allowed e from by simpa only [o,
      Checked, EarlyValue] using hx)

theorem runEarly {α : Type} (x : SailME α α) (h : Early x) : Body (SailME.run x) := by
  intro s
  have hx := h s
  unfold SailME.run PreSail.PreSailME.run
  cases o : x s with
  | error e t => simpa only [bind, EStateM.bind, ExceptT.run, o, Checked, EarlyValue] using (show
    Allowed e from by simpa only [o, Checked, EarlyValue] using hx)
  | ok v t =>
    rw [o] at hx
    rcases v with (e | v) | v
    · simpa only [bind, EStateM.bind, ExceptT.run, o, throwThe, throw, MonadExceptOf.throw,
        EStateM.throw, Checked, EarlyValue] using hx
    · simp only [bind, EStateM.bind, ExceptT.run, o, pure, EStateM.pure, Checked, EarlyValue] <;>
        trivial
    · simp only [bind, EStateM.bind, ExceptT.run, o, pure, EStateM.pure, Checked, EarlyValue] <;>
        trivial

theorem earlyPure {ε α : Type} (v : α) : Early (pure v : SailME ε α) := fun _ => trivial
theorem earlyThrow {ε α : Type} (v : ε) : Early (SailME.throw v : SailME ε α) := fun _ => trivial
theorem earlyUser {ε α : Type} (e : exception) (h : Allowed (.User e)) :
    Early (sailThrow e : SailME ε α) := fun _ => h
theorem earlyIte {ε α : Type} {p : Prop} {d : Decidable p} {a b : SailME ε α}
    (ha : p → Early a) (hb : ¬p → Early b) : Early (@ite _ p d a b) := by
  cases d with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h


theorem msr_ite {α : Type} {p : Prop} {inst : Decidable p} {a b : SailM α}
    (ha : p → Body a) (hb : ¬ p → Body b) : Body (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h
theorem msr_dite {α : Type} {p : Prop} {inst : Decidable p} {a : p → SailM α} {b : ¬ p → SailM α}
    (ha : ∀ h, Body (a h)) (hb : ∀ h, Body (b h)) : Body (@dite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [dite_eq_left h] using ha h
  | isFalse h => simpa only [dite_eq_right h] using hb h
theorem msr_map {α β : Type} (f : α → β) (m : SailM α) (hm : Body m) : Body (f <$> m) :=
  bind_keeps hm (fun a => pure_keeps (f a))
theorem msr_cast {γ β : Type} {a b : γ} (m : SailM β) (h : b = a) (hm : Body m) :
    Body (@Eq.ndrec_symm γ a (fun _ => SailM β) m b h) := by cases h; exact hm
theorem msr_forM {σ : Type} (xs : List σ) (f : σ → SailM PUnit) (hf : ∀ x, Body (f x)) :
    Body (xs.forM f) := by
  induction xs with
  | nil => exact pure_keeps _
  | cons x xs ih => exact bind_keeps (hf x) (fun _ => ih)
theorem msr_forIn {σ β : Type} (xs : List σ) (init : β) (f : σ → β → SailM (ForInStep β))
    (hf : ∀ x b, Body (f x b)) : Body (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact pure_keeps _
  | cons x xs ih =>
    simp only [List.forIn_cons]
    exact bind_keeps (hf x init) fun r => by
      cases r with
      | done _ => exact pure_keeps _
      | yield _ => exact ih _
theorem msr_while {σ : Type} (fuel : Nat) (cond : σ → SailM Bool) (init : σ) (body : σ → SailM σ)
    (hc : ∀ x, Body (cond x)) (hb : ∀ x, Body (body x)) :
    Body (sailWhileFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero => exact fun _ => trivial
  | succ n ih =>
    unfold sailWhileFuelM
    exact bind_keeps (hc init) fun b => by
      cases b
      · exact pure_keeps init
      · exact bind_keeps (hb init) fun next => ih next
theorem msr_intLoop {β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i h v, Body (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    Body (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left mem]
    exact bind_keeps (hb idx mem v) fun r => by
      cases r with
      | done _ => exact pure_keeps _
      | yield _ => exact ih _
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right out]
    exact pure_keeps _
theorem msr_intForIn {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (hb : ∀ i v, Body (body i v)) :
    Body (forIn range init body) :=
  msr_intLoop range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)


theorem msr_pick {α : Type} (l : ChoiceLabel) (xs : List α) : Body (ArmFull.internal_pick_at l xs :
  SailM α) := by
  cases xs with
  | nil => exact (fun _ => trivial)
  | cons a rest =>
    show Body (PreSail.chooseAt (.fin rest.length) l >>= fun i => pure ((a :: rest).get i))
    exact bind_keeps ((fun _ => trivial)) fun _ => pure_keeps _

theorem msr_range (l : ChoiceLabel) (lo hi : Int) : Body (ArmFull.undefined_range_at l lo hi :
  SailM Int) := by
  unfold ArmFull.undefined_range_at PreSail.undefined_range_at
  split
  · exact bind_keeps ((fun _ => trivial)) fun _ => pure_keeps _
  · exact (fun _ => trivial)

open Lean Elab Tactic in
elab "tag_goal " c:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let n ← resolveGlobalConstNoOverload c
  guard (t.getAppFn.isConstOf n)

macro "tag_step" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_known IsaWitness.Std.UserView.Decode.MsrTags.Known
  | (tag_goal Early; first
    | (ev_head Bind.bind; refine earlyBind ?_ (fun _ => ?_))
    | (ev_head Pure.pure; exact earlyPure _)
    | (ev_head ite; refine earlyIte (fun _ => ?_) (fun _ => ?_))
    | (ev_head liftM; refine liftEarly _ ?_)
    | (ev_head MonadLiftT.monadLift; refine liftEarly _ ?_)
    | (ev_head MonadLift.monadLift; refine liftEarly _ ?_)
    | (ev_head ArmFull.SailME.throw; exact earlyThrow _)
    | (ev_head ArmFull.sailThrow; exact earlyUser _ trivial))
  | (tag_goal Body; first
    | (ev_head Bind.bind; refine bind_keeps ?_ (fun _ => ?_))
    | (ev_head Pure.pure; exact pure_keeps _)
    | (ev_head ite; refine msr_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head dite; refine msr_dite (fun _ => ?_) (fun _ => ?_))
    | (ev_head ArmFull.assert; exact assert_keeps _ _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.assert; exact assert_keeps _ _)
    | (ev_head ArmFull.SailME.run; refine runEarly _ ?_)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine runEarly _ ?_)
    | (ev_head Functor.map; refine msr_map _ _ ?_)
    | (ev_head Eq.ndrec_symm; refine msr_cast _ _ ?_)
    | (ev_head List.forM; refine msr_forM _ _ (fun _ => ?_))
    | (ev_head ForIn.forIn; refine msr_intForIn _ _ _ (fun _ _ => ?_))
    | (ev_head ForIn.forIn; refine msr_forIn _ _ _ (fun _ _ => ?_))
    | (ev_head ArmFull.sailWhileFuelM; refine msr_while _ _ _ _ (fun _ => ?_) (fun _ => ?_))
    | (ev_head IntRange.forIn'.loop; refine msr_intLoop _ _ (fun _ _ _ => ?_) _ _ _)
    | (ev_head ArmFull.internal_pick_at; exact msr_pick _ _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; exact msr_pick _ _)
    | (ev_head ArmFull.undefined_range_at; exact msr_range _ _ _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at; exact msr_range _ _ _)
    | (ev_head ArmFull.readReg; exact fun _ => trivial)
    | (ev_head ArmFull.writeReg; exact fun _ => trivial)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact fun _ => trivial)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact fun _ => trivial)
    | (ev_head ArmFull.occLabel; exact fun _ => trivial)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact fun _ => trivial)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact fun _ => trivial)
    | (ev_head ArmFull.undefined_int_at; exact fun _ => trivial)
    | (ev_head ArmFull.undefined_bool_at; exact fun _ => trivial)
    | (ev_head ArmFull.undefined_bitvector_at; exact fun _ => trivial)
    | (ev_head ArmFull.sailThrow; exact fun _ => trivial)
    | (ev_head EStateM.throw; exact fun _ => trivial)
    | (ev_head MonadExceptOf.throw; exact fun _ => trivial)
    | (ev_head MonadExcept.throw; exact fun _ => trivial))
  | ev_cases
  | ev_casesOn)

open Lean Elab Command in
elab "#tag_gen " root:ident : command => do
  let script ← `(Parser.Tactic.tacticSeq| repeat' (first | tag_step | ev_unfold_head))
  propGenRun root (mkIdent `IsaWitness.Std.UserView.Decode.MsrTags.Body)
    (mkIdent `IsaWitness.Std.UserView.Decode.MsrTags.Known) script 0 none

end IsaWitness.Std.UserView.Decode.MsrTags
end
