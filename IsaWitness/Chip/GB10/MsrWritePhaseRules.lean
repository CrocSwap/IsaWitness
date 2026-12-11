/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWritePhase
public import IsaWitness.Std.Model.Closure.Core
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Chip.GB10.MsrWritePhase
import Lean

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
theorem msr_ite_true {α : Type} {c : Bool} {a b : SailM α} (hc : c = true) (ha : Keeps a) :
    Keeps (if c = true then a else b) := by simpa only [hc, ite_true] using ha
theorem msr_ite_false {α : Type} {c : Bool} {a b : SailM α} (hc : c = false) (hb : Keeps b) :
    Keeps (if c = true then a else b) := by simpa only [hc, Bool.false_eq_true, ite_false] using hb
theorem msr_ite {α : Type} {p : Prop} {inst : Decidable p} {a b : SailM α}
    (ha : p → Keeps a) (hb : ¬ p → Keeps b) : Keeps (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h
theorem msr_dite {α : Type} {p : Prop} {inst : Decidable p} {a : p → SailM α} {b : ¬ p → SailM α}
    (ha : ∀ h, Keeps (a h)) (hb : ∀ h, Keeps (b h)) : Keeps (@dite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [dite_eq_left h] using ha h
  | isFalse h => simpa only [dite_eq_right h] using hb h
theorem msr_map {α β : Type} (f : α → β) (m : SailM α) (hm : Keeps m) : Keeps (f <$> m) :=
  bind_keeps hm (fun a => pure_keeps (f a))
theorem msr_cast {γ β : Type} {a b : γ} (m : SailM β) (h : b = a) (hm : Keeps m) :
    Keeps (@Eq.ndrec_symm γ a (fun _ => SailM β) m b h) := by cases h; exact hm
theorem msr_forM {σ : Type} (xs : List σ) (f : σ → SailM PUnit) (hf : ∀ x, Keeps (f x)) :
    Keeps (xs.forM f) := by
  induction xs with
  | nil => exact pure_keeps _
  | cons x xs ih => exact bind_keeps (hf x) (fun _ => ih)
theorem msr_forIn {σ β : Type} (xs : List σ) (init : β) (f : σ → β → SailM (ForInStep β))
    (hf : ∀ x b, Keeps (f x b)) : Keeps (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact pure_keeps _
  | cons x xs ih =>
    simp only [List.forIn_cons]
    exact bind_keeps (hf x init) fun r => by
      cases r with
      | done _ => exact pure_keeps _
      | yield _ => exact ih _
theorem msr_while {σ : Type} (fuel : Nat) (cond : σ → SailM Bool) (init : σ) (body : σ → SailM σ)
    (hc : ∀ x, Keeps (cond x)) (hb : ∀ x, Keeps (body x)) :
    Keeps (sailWhileFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero => exact ofFrame (fun _ => rfl)
  | succ n ih =>
    unfold sailWhileFuelM
    exact bind_keeps (hc init) fun b => by
      cases b
      · exact pure_keeps init
      · exact bind_keeps (hb init) fun next => ih next
theorem msr_intLoop {β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i h v, Keeps (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    Keeps (IntRange.forIn'.loop range body v idx al) := by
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
    (body : Int → β → SailM (ForInStep β)) (hb : ∀ i v, Keeps (body i v)) :
    Keeps (forIn range init body) :=
  msr_intLoop range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)


def KeepsME {ε α : Type} (a : SailME ε α) : Prop := Keeps (ExceptT.run a)

theorem msr_pureME {ε α : Type} (v : α) : KeepsME (pure v : SailME ε α) :=
  fun _ ctx => ctx

theorem msr_throwME {ε α : Type} (v : ε) : KeepsME (SailME.throw v : SailME ε α) :=
  fun _ ctx => ctx

theorem msr_throwUserME {ε α : Type} (e : exception) : KeepsME (sailThrow e : SailME ε α) :=
  ofFrame (fun _ => rfl)

theorem msr_bindME {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β}
    (hx : KeepsME x) (hk : ∀ a, KeepsME (k a)) : KeepsME (x >>= k) := by
  apply bind_keeps hx
  intro branch
  cases branch with
  | error => exact pure_keeps _
  | ok a => exact hk a

theorem msr_liftME {ε α : Type} (x : SailM α) (hx : Keeps x) : KeepsME (liftM x : SailME ε α) :=
  bind_keeps hx fun _ => pure_keeps _

theorem msr_runSME {α : Type} (x : SailME α α) (hx : KeepsME x) : Keeps (SailME.run x) := by
  apply bind_keeps hx
  intro branch
  rcases branch with (err | v) | v
  · exact ofFrame (fun s => by cases err <;> rfl)
  · exact pure_keeps _
  · exact pure_keeps _
theorem msr_iteME {ε α : Type} {p : Prop} {inst : Decidable p} {a b : SailME ε α}
    (ha : p → KeepsME a) (hb : ¬ p → KeepsME b) : KeepsME (@ite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using ha h
  | isFalse h => simpa only [ite_eq_right h] using hb h
theorem msr_diteME {ε α : Type} {p : Prop} {inst : Decidable p} {a : p → SailME ε α} {b : ¬ p → SailME ε α}
    (ha : ∀ h, KeepsME (a h)) (hb : ∀ h, KeepsME (b h)) : KeepsME (@dite _ p inst a b) := by
  cases inst with
  | isTrue h => simpa only [dite_eq_left h] using ha h
  | isFalse h => simpa only [dite_eq_right h] using hb h
theorem msr_castME {ε γ β : Type} {a b : γ} (m : SailME ε β) (h : b = a) (hm : KeepsME m) :
    KeepsME (@Eq.ndrec_symm γ a (fun _ => SailME ε β) m b h) := by cases h; exact hm
theorem msr_whileME {ε σ : Type} (fuel : Nat) (cond : σ → SailME ε Bool) (init : σ) (body : σ → SailME ε σ)
    (hc : ∀ x, KeepsME (cond x)) (hb : ∀ x, KeepsME (body x)) :
    KeepsME (sailWhileFuelM fuel cond init body) := by
  induction fuel generalizing init with
  | zero => exact ofFrame (fun _ => rfl)
  | succ n ih =>
    unfold sailWhileFuelM
    exact msr_bindME (hc init) fun b => by
      cases b
      · exact msr_pureME init
      · exact msr_bindME (hb init) fun next => ih next
theorem msr_mapME {ε α β : Type} (f : α → β) (m : SailME ε α) (hm : KeepsME m) :
    KeepsME (f <$> m) := msr_bindME hm (fun a => msr_pureME (f a))
theorem msr_intLoopME {ε β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailME ε (ForInStep β))
    (hb : ∀ i h v, KeepsME (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    KeepsME (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left mem]
    exact msr_bindME (hb idx mem v) fun r => by
      cases r with
      | done _ => exact msr_pureME _
      | yield _ => exact ih _
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right out]
    exact msr_pureME _
theorem msr_intForInME {ε β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailME ε (ForInStep β)) (hb : ∀ i v, KeepsME (body i v)) :
    KeepsME (forIn range init body) :=
  msr_intLoopME range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

theorem msr_pick {α : Type} (l : ChoiceLabel) (xs : List α) : Keeps (ArmFull.internal_pick_at l xs : SailM α) := by
  cases xs with
  | nil => exact ofFrame (fun _ => rfl)
  | cons a rest =>
    show Keeps (PreSail.chooseAt (.fin rest.length) l >>= fun i => pure ((a :: rest).get i))
    exact bind_keeps (ofFrame (fun _ => rfl)) fun _ => pure_keeps _

theorem msr_range (l : ChoiceLabel) (lo hi : Int) : Keeps (ArmFull.undefined_range_at l lo hi : SailM Int) := by
  unfold ArmFull.undefined_range_at PreSail.undefined_range_at
  split
  · exact bind_keeps (ofFrame (fun _ => rfl)) fun _ => pure_keeps _
  · exact ofFrame (fun _ => rfl)

theorem msr_bindME_undef {ε β : Type} {x : SailM Unit} {k : Unit → SailME ε β}
    (hx : ∀ s, s.regs.PSTATE.EL = 0#2 → x s = .error (.User (.Error_Undefined ())) s) :
    KeepsME ((liftM x : SailME ε Unit) >>= k) := by
  intro s ctx
  change CycleOutcomeReady Active CycleEpilogueReady
    (EStateM.bind (EStateM.bind x (fun a => pure (Except.ok a))) (ExceptT.bindCont k) s)
  simp only [EStateM.bind, hx s ((cycleExecReady_iff _).1 ctx.phase).1.user.el0]
  exact ctx
open Lean Elab Tactic in
elab "ev_msr_read_pstate_bind" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.getAppFn.isConstOf ``Keeps do failure
  let some m := t.getAppArgs.back? | failure
  let m := m.consumeMData
  unless m.getAppFn.isConstOf ``Bind.bind do failure
  let args := m.getAppArgs
  let some lhs := args[4]? | failure
  let lhs := lhs.consumeMData
  let lhsFn := lhs.getAppFn.consumeMData
  unless lhsFn.isConstOf ``ArmFull.readReg || lhsFn.isConstOf ``Sail.ConcurrencyInterfaceV1.PreSail.readReg do failure
  unless lhs.getAppArgs.any (fun a => a.consumeMData.isConstOf ``ArmFull.Register.PSTATE) do failure
  evalTactic (← `(tactic| refine readPstate_bind _ (fun _ _ _ => ?_)))

open Lean Elab Tactic in
elab "msr_prune_ite" : tactic => do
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
      | (apply msr_ite_true; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (apply msr_ite_false; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (refine msr_ite (fun _ => ?_) (fun _ => ?_))))
  else
    evalTactic (← `(tactic| refine msr_ite (fun _ => ?_) (fun _ => ?_)))

macro "msr_step_no_unfold" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap; apply trap_keeps <;> decide)
  | (ev_head ArmFull.Functions.AArch64_UnallocatedSysRegAccess; exact fallback _ _ _ _ _ _)
  | ev_msr_read_pstate_bind
  | (ev_head Bind.bind; refine bind_keeps ?_ (fun _ => ?_))
  | (ev_head ite; msr_prune_ite)
  | (ev_head dite; refine msr_dite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact pure_keeps _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact read_keeps _)
  | (ev_head ArmFull.readReg; exact read_keeps _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; first | (apply pstate_keeps <;> assumption) | msr_concrete_write)
  | (ev_head ArmFull.writeReg; first | (apply pstate_keeps <;> assumption) | msr_concrete_write)
  | (ev_head ArmFull.sailThrow; exact throw_keeps _)
  | (ev_head ArmFull.occLabel; exact ofFrame (fun _ => rfl))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ofFrame (fun _ => rfl))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ofFrame (fun _ => rfl))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ofFrame (fun _ => rfl))
  | (ev_head ArmFull.undefined_bitvector_at; exact ofFrame (fun _ => rfl))
  | (ev_head ArmFull.undefined_bool_at; exact ofFrame (fun _ => rfl))
  | (ev_head ArmFull.undefined_int_at; exact ofFrame (fun _ => rfl))
  | (ev_head ArmFull.undefined_nat_at; exact ofFrame (fun _ => rfl))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at; exact ofFrame (fun _ => rfl))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bool_at; exact ofFrame (fun _ => rfl))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at; exact ofFrame (fun _ => rfl))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at; exact ofFrame (fun _ => rfl))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeByte; exact ofFrame (fun _ => rfl))
  | (ev_head ArmFull.assert; exact assert_keeps _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.assert; exact assert_keeps _ _)
  | (ev_head MonadExcept.throw; exact ofFrame (fun _ => rfl))
  | (ev_head MonadExceptOf.throw; exact ofFrame (fun _ => rfl))
  | (ev_head EStateM.throw; exact ofFrame (fun _ => rfl))
  | (ev_head ArmFull.internal_pick_at; exact msr_pick _ _)
  | (ev_head ArmFull.undefined_range_at; exact msr_range _ _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; exact msr_pick _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at; exact msr_range _ _ _)
  | (ev_head Functor.map; refine msr_map _ _ ?_)
  | (ev_head Eq.ndrec_symm; refine msr_cast _ _ ?_)
  | (ev_head List.forM; refine msr_forM _ _ (fun _ => ?_))
  | (ev_head ForIn.forIn; first | (refine msr_intForIn _ _ _ (fun _ _ => ?_)) | (refine msr_forIn _ _ _ (fun _ _ => ?_)))
  | (ev_head ArmFull.sailWhileFuelM; refine msr_while _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head IntRange.forIn'.loop; refine msr_intLoop _ _ (fun _ _ _ => ?_) _ _ _)
  | (ev_head ArmFull.SailME.run; refine msr_runSME _ ?_)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine msr_runSME _ ?_)
  | (ev_head Bind.bind; refine msr_bindME ?_ (fun _ => ?_))
  | (ev_head ite; refine msr_iteME (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; refine msr_diteME (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact msr_pureME _)
  | (ev_head ArmFull.SailME.throw; exact msr_throwME _)
  | (ev_head ArmFull.sailThrow; exact msr_throwUserME _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw; exact msr_throwME _)
  | (ev_head MonadLiftT.monadLift; refine msr_liftME _ ?_)
  | (ev_head MonadLift.monadLift; refine msr_liftME _ ?_)
  | (ev_head liftM; refine msr_liftME _ ?_)
  | (ev_head Eq.ndrec_symm; refine msr_castME _ _ ?_)
  | (ev_head ArmFull.sailWhileFuelM; refine msr_whileME _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine msr_mapME _ _ ?_)
  | (ev_head ForIn.forIn; refine msr_intForInME _ _ _ (fun _ _ => ?_))
  | ev_casesOn
  | ev_cases
  | ev_known IsaWitness.Chip.GB10.MsrPhase.Known
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])
  | assumption
  | rfl
  | decide)

macro "msr_steps_no_unfold" : tactic => `(tactic| repeat' msr_step_no_unfold)

macro "msr_steps" : tactic => `(tactic| repeat' (first
  | msr_steps_no_unfold
  | (ev_unfold_head)))

open Lean Elab Command in
elab "#msr_gen " root:ident : command => do
  let script ← `(Parser.Tactic.tacticSeq| msr_steps)
  propGenRun root (mkIdent `IsaWitness.Chip.GB10.MsrPhase.Keeps)
    (mkIdent `IsaWitness.Chip.GB10.MsrPhase.Known) script 0 none

end IsaWitness.Chip.GB10.MsrPhase
end
