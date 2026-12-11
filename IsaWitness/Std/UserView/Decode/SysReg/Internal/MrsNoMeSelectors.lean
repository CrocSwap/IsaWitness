/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeWrapper
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeHelpers
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg67
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeWrapper
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeReadHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeReadFallback
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead00
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead06
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead07
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead09
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead10
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead11
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead14

public section

open Lean Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- Register state differs from `r0` at most at GPR `t`. -/
def OnlyGprAt (t : BitVec 5) (r0 r : Regs) : Prop :=
  r = r0 ∨ ∃ v : BitVec 64, r = setGprRegs t.toNat v r0

theorem onlyGpr_refl (t : BitVec 5) (r0 : Regs) : OnlyGprAt t r0 r0 := Or.inl rfl

def getGprRegs (n : Nat) (r : Regs) : BitVec 64 :=
  match n with
  | 0 => Register.R0.get r | 1 => Register.R1.get r | 2 => Register.R2.get r | 3 => Register.R3.get r
  | 4 => Register.R4.get r | 5 => Register.R5.get r | 6 => Register.R6.get r | 7 => Register.R7.get r
  | 8 => Register.R8.get r | 9 => Register.R9.get r | 10 => Register.R10.get r | 11 => Register.R11.get r
  | 12 => Register.R12.get r | 13 => Register.R13.get r | 14 => Register.R14.get r | 15 => Register.R15.get r
  | 16 => Register.R16.get r | 17 => Register.R17.get r | 18 => Register.R18.get r | 19 => Register.R19.get r
  | 20 => Register.R20.get r | 21 => Register.R21.get r | 22 => Register.R22.get r | 23 => Register.R23.get r
  | 24 => Register.R24.get r | 25 => Register.R25.get r | 26 => Register.R26.get r | 27 => Register.R27.get r
  | 28 => Register.R28.get r | 29 => Register.R29.get r | 30 => Register.R30.get r | _ => 0#64

private theorem ref_gpr_set_set (i : Nat) (h : i < 31) (v v0 : BitVec 64) (r : Regs) :
    (Regs.ref_gpr i h).set v ((Regs.ref_gpr i h).set v0 r) = (Regs.ref_gpr i h).set v r := by
  simp only [Regs.ref_gpr_set, Vector.set_set]

private theorem ref_gpr_set_get (i : Nat) (h : i < 31) (r : Regs) :
    (Regs.ref_gpr i h).set ((Regs.ref_gpr i h).get r) r = r := by
  simp only [Regs.ref_gpr_get, Regs.ref_gpr_set]
  have hv : r.gpr.set i (r.gpr[i]'h) h = r.gpr := by
    apply Vector.ext; intro j hj
    by_cases hji : j = i
    · subst hji; simp [Vector.getElem_set_self]
    · exact Vector.getElem_set_ne h hj (Ne.symm hji)
  rw [hv]

private theorem setGprRegs_setGprRegs (n : Nat) (v v0 : BitVec 64) (r0 : Regs) :
    setGprRegs n v (setGprRegs n v0 r0) = setGprRegs n v r0 := by
  unfold setGprRegs
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | rfl | exact ref_gpr_set_set _ _ v v0 r0

private theorem setGprRegs_getGprRegs (n : Nat) (r0 : Regs) :
    setGprRegs n (getGprRegs n r0) r0 = r0 := by
  unfold setGprRegs getGprRegs
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | rfl | exact ref_gpr_set_get _ _ r0

theorem onlyGpr_setGpr (t : BitVec 5) (r0 r : Regs) (v : BitVec 64)
    (h : OnlyGprAt t r0 r) : OnlyGprAt t r0 (setGprRegs t.toNat v r) := by
  rcases h with rfl | ⟨v0, rfl⟩
  · exact Or.inr ⟨v, rfl⟩
  · exact Or.inr ⟨v, setGprRegs_setGprRegs t.toNat v v0 r0⟩

theorem onlyGpr_pstate (t : BitVec 5) (r0 r : Regs) (h : OnlyGprAt t r0 r) :
    r.PSTATE = r0.PSTATE := by
  rcases h with rfl | ⟨v, rfl⟩
  · rfl
  · unfold setGprRegs; split <;> rfl

theorem onlyGpr_pmu (t : BitVec 5) (r0 r : Regs) (h : OnlyGprAt t r0 r) :
    PmuCountersWellFormed r ↔ PmuCountersWellFormed r0 := by
  rcases h with rfl | ⟨v, rfl⟩
  · exact Iff.rfl
  · unfold setGprRegs; split <;> exact Iff.rfl

theorem onlyGpr_pmselr (t : BitVec 5) (r0 r : Regs) (h : OnlyGprAt t r0 r) :
    Register.PMSELR_EL0.get r = Register.PMSELR_EL0.get r0 := by
  rcases h with rfl | ⟨v, rfl⟩
  · rfl
  · unfold setGprRegs
    rcases t.toNat with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem onlyGpr_restore (t : BitVec 5) (r0 r : Regs) (h : OnlyGprAt t r0 r) :
    setGprRegs t.toNat (getGprRegs t.toNat r0) r = r0 := by
  rcases h with rfl | ⟨v, rfl⟩
  · exact setGprRegs_getGprRegs t.toNat r
  · rw [setGprRegs_setGprRegs]; exact setGprRegs_getGprRegs t.toNat r0

/-- Read-side computation that never returns `.ok` at EL0 under `SysEl0Ctx`. -/
def KeepsSysEl0NoOk {α : Type} (m : SailM α) : Prop :=
  ∀ s, SysEl0Ctx s.regs →
    match m s with
    | .ok _ _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

/-- Read-side computation that only modifies GPR `t` on `.ok ()`. -/
def KeepsSysEl0OnlyGpr (t : BitVec 5) {α : Type} (m : SailM α) : Prop :=
  ∀ s, SysEl0Ctx s.regs →
    match m s with
    | .ok _ u => OnlyGprAt t s.regs u.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

def KeepsSysEl0NoOkSeg (m : SailM Bool) : Prop :=
  ∀ s, SysEl0Ctx s.regs →
    match m s with
    | .ok true u => u.regs = s.regs
    | .ok false _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

def KeepsSysEl0OnlyGprSeg (t : BitVec 5) (m : SailM Bool) : Prop :=
  ∀ s, SysEl0Ctx s.regs →
    match m s with
    | .ok true u => u.regs = s.regs
    | .ok false u => OnlyGprAt t s.regs u.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

theorem ksno_of_el0_undef {α : Type} {m : SailM α}
    (h : ∀ s, s.regs.PSTATE.EL = 0#2 → m s = .error (.User (.Error_Undefined ())) s) :
    KeepsSysEl0NoOk m := by
  intro s ctx; rw [h s ctx.el0]; exact Or.inl rfl

theorem ksno_throwUndef {α : Type} : KeepsSysEl0NoOk (sailThrow (.Error_Undefined ()) : SailM α) :=
  fun _ _ => Or.inl rfl

theorem ksno_trap (el : BitVec 2) (ec : Int)
    (hel : el = EL1 ∨ el = EL2 ∨ el = EL3)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) :
    KeepsSysEl0NoOk (AArch64_SystemAccessTrap el ec) := by
  intro s ctx
  have h := kse_trap el ec hel hec s ctx
  cases o : AArch64_SystemAccessTrap el ec s with
  | ok a t => exact absurd o (systemAccessTrap_noOk el ec s a t)
  | error e t => rw [o] at h; cases e <;> exact h

theorem ksno_bind_read {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsSysEl0Read m) (hk : ∀ a, KeepsSysEl0NoOk (k a)) : KeepsSysEl0NoOk (m >>= k) := by
  intro s ctx; have h1 := hm s ctx; cases o : m s with
  | ok a t => rw [o] at h1; simp only [bind, EStateM.bind, o]; exact hk a t (h1.symm ▸ ctx)
  | error e t => rw [o] at h1; simp only [bind, EStateM.bind, o]; cases e <;> exact h1

theorem ksno_bind_readPstate {α : Type} {k : ProcState → SailM α}
    (hk : ∀ p, p.EL = 0#2 → p.nRW = 0#1 → KeepsSysEl0NoOk (k p)) :
    KeepsSysEl0NoOk (readReg Register.PSTATE >>= k) := by
  intro s ctx; simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply]
  exact hk s.regs.PSTATE ctx.el0 ctx.a64 s ctx

theorem ksno_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsSysEl0NoOk a) (hb : ¬ c → KeepsSysEl0NoOk b) : KeepsSysEl0NoOk (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem ksno_ite_true {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (hc : c) (ha : KeepsSysEl0NoOk a) : KeepsSysEl0NoOk (if c then a else b) := by
  simpa only [ite_eq_left hc] using ha

theorem ksno_ite_false {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (hc : ¬ c) (hb : KeepsSysEl0NoOk b) : KeepsSysEl0NoOk (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

theorem ksog_of_ksno (t : BitVec 5) {α : Type} {m : SailM α} (h : KeepsSysEl0NoOk m) :
    KeepsSysEl0OnlyGpr t m := by
  intro s ctx; have hm := h s ctx; cases o : m s with
  | ok a u => rw [o] at hm; exact False.elim hm
  | error e u => rw [o] at hm; cases e <;> exact hm

theorem ksog_pure (t : BitVec 5) {α : Type} (a : α) : KeepsSysEl0OnlyGpr t (pure a : SailM α) :=
  fun _ _ => Or.inl rfl

theorem ksog_x_set (t : BitVec 5) (v : BitVec 64) :
    KeepsSysEl0OnlyGpr t (X_set (t.toNat : Int) 64 v) := by
  intro s _; rw [x_set_64_eq t v s]; exact Or.inr ⟨v, rfl⟩

theorem ksog_bind_read (t : BitVec 5) {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsSysEl0Read m) (hk : ∀ a, KeepsSysEl0OnlyGpr t (k a)) : KeepsSysEl0OnlyGpr t (m >>= k) := by
  intro s ctx; have h1 := hm s ctx; cases o : m s with
  | ok a u =>
    rw [o] at h1; simp only [bind, EStateM.bind, o]
    have h2 := hk a u (h1.symm ▸ ctx)
    cases o2 : k a u with
    | ok b w => rw [o2] at h2; exact h1 ▸ h2
    | error e w => rw [o2] at h2; cases e <;> exact h2
  | error e u => rw [o] at h1; simp only [bind, EStateM.bind, o]; cases e <;> exact h1

theorem ksog_bind_readPstate (t : BitVec 5) {α : Type} {k : ProcState → SailM α}
    (hk : ∀ p, p.EL = 0#2 → p.nRW = 0#1 → KeepsSysEl0OnlyGpr t (k p)) :
    KeepsSysEl0OnlyGpr t (readReg Register.PSTATE >>= k) := by
  intro s ctx; simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply]
  exact hk s.regs.PSTATE ctx.el0 ctx.a64 s ctx

theorem ksog_ite (t : BitVec 5) {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsSysEl0OnlyGpr t a) (hb : ¬ c → KeepsSysEl0OnlyGpr t b) :
    KeepsSysEl0OnlyGpr t (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem ksog_ite_true (t : BitVec 5) {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (hc : c) (ha : KeepsSysEl0OnlyGpr t a) : KeepsSysEl0OnlyGpr t (if c then a else b) := by
  simpa only [ite_eq_left hc] using ha

theorem ksog_ite_false (t : BitVec 5) {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (hc : ¬ c) (hb : KeepsSysEl0OnlyGpr t b) : KeepsSysEl0OnlyGpr t (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

theorem ksnoseg_pure_true : KeepsSysEl0NoOkSeg (pure true) := fun _ _ => rfl
theorem ksnoseg_ite {c : Prop} [Decidable c] {a b : SailM Bool}
    (ha : c → KeepsSysEl0NoOkSeg a) (hb : ¬ c → KeepsSysEl0NoOkSeg b) : KeepsSysEl0NoOkSeg (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h
theorem ksnoseg_handler {m : SailM Unit} (hm : KeepsSysEl0NoOk m) :
    KeepsSysEl0NoOkSeg (do m; pure false) := by
  intro s ctx; have h := hm s ctx; cases o : m s with
  | ok a u => rw [o] at h; exact False.elim h
  | error e u => rw [o] at h; simp only [bind, EStateM.bind, o]; cases e <;> exact h

theorem ksogseg_pure_true (t : BitVec 5) : KeepsSysEl0OnlyGprSeg t (pure true) := fun _ _ => rfl
theorem ksogseg_ite (t : BitVec 5) {c : Prop} [Decidable c] {a b : SailM Bool}
    (ha : c → KeepsSysEl0OnlyGprSeg t a) (hb : ¬ c → KeepsSysEl0OnlyGprSeg t b) :
    KeepsSysEl0OnlyGprSeg t (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h
theorem ksogseg_handler (t : BitVec 5) {m : SailM Unit} (hm : KeepsSysEl0OnlyGpr t m) :
    KeepsSysEl0OnlyGprSeg t (do m; pure false) := by
  intro s ctx; have h := hm s ctx; cases o : m s with
  | ok a u => rw [o] at h; simp only [bind, EStateM.bind, o, pure, EStateM.pure]; exact h
  | error e u => rw [o] at h; simp only [bind, EStateM.bind, o]; cases e <;> exact h

theorem ksno_chain_seg {seg : SailM Bool} {rest : SailM Unit}
    (hseg : KeepsSysEl0NoOkSeg seg) (hrest : KeepsSysEl0NoOk rest) :
    KeepsSysEl0NoOk (do let b ← seg; if b then rest else pure ()) := by
  intro s ctx; have h1 := hseg s ctx; cases o : seg s with
  | ok b u =>
    rw [o] at h1; simp only [bind, EStateM.bind, o]
    cases b with
    | true => simp only [ite_true]; exact hrest u (h1.symm ▸ ctx)
    | false => exact False.elim h1
  | error e u => rw [o] at h1; simp only [bind, EStateM.bind, o]; cases e <;> exact h1

theorem ksog_chain_seg (t : BitVec 5) {seg : SailM Bool} {rest : SailM Unit}
    (hseg : KeepsSysEl0OnlyGprSeg t seg) (hrest : KeepsSysEl0OnlyGpr t rest) :
    KeepsSysEl0OnlyGpr t (do let b ← seg; if b then rest else pure ()) := by
  intro s ctx; have h1 := hseg s ctx; cases o : seg s with
  | ok b u =>
    rw [o] at h1; simp only [bind, EStateM.bind, o]
    cases b with
    | true =>
      simp only [ite_true]
      have h2 := hrest u (h1.symm ▸ ctx)
      cases o2 : rest u with
      | ok a w => rw [o2] at h2; exact h1 ▸ h2
      | error e w => rw [o2] at h2; cases e <;> exact h2
    | false => simp only [Bool.false_eq_true, ite_false, pure, EStateM.pure]; exact h1
  | error e u => rw [o] at h1; simp only [bind, EStateM.bind, o]; cases e <;> exact h1

theorem cond_false_of_ne {c1 c2 c3 c4 c5 : Bool} (h : ((c2 && c3) && c4) = false) :
    (((((c1 && c2) && c3) && c4) && c5) : Bool) = false := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> simp_all

theorem cond_false_of_c1 {c1 c2 c3 c4 c5 : Bool} (h : c1 = false) :
    (((((c1 && c2) && c3) && c4) && c5) : Bool) = false := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> simp_all

theorem cond_false_of_c15 {c1 c2 c3 c4 c5 : Bool} (h : (c1 && c5) = false) :
    (((((c1 && c2) && c3) && c4) && c5) : Bool) = false := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> simp_all

theorem kr_pmcr_get (v : BitVec 64) : KeepsEl0Read (__get_PMCR_EL0 v) := by
  unfold __get_PMCR_EL0
  repeat' (first | kr_step_no_unfold | (ev_head ArmFull.Functions.__IMPDEF_boolean; exact fun _ _ _ => rfl))

elab "ev_last_head " id:ident : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some m := t.getAppArgs.back? | failure
  let fn := m.consumeMData.getAppFn.consumeMData
  let name ← resolveGlobalConstNoOverload id
  unless fn.isConstOf name do failure

elab "ev_last_pstate_bind" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some m := t.getAppArgs.back? | failure
  let m := m.consumeMData
  unless m.getAppFn.isConstOf ``Bind.bind do failure
  let some lhs := m.getAppArgs[4]? | failure
  let lhs := lhs.consumeMData
  let lhsFn := lhs.getAppFn.consumeMData
  unless lhsFn.isConstOf ``ArmFull.readReg || lhsFn.isConstOf ``Sail.ConcurrencyInterfaceV1.PreSail.readReg do failure
  unless lhs.getAppArgs.any (fun a => a.consumeMData.isConstOf ``ArmFull.Register.PSTATE) do failure

macro "ksno_step" : tactic => `(tactic| first
  | ev_beta | ev_jp | ev_hyp
  | (ev_last_pstate_bind; refine ksno_bind_readPstate (fun _ _ _ => ?_))
  | (ev_last_head Bind.bind; first
      | (refine ksno_bind_read ?_ (fun _ => ?_); ksr_mrs_leaf)
      | (refine ksno_bind_read ?_ (fun _ => ?_); focus ((repeat' ksr_mrs_step); done)))
  | (ev_last_head ite; first
      | (apply ksno_ite_true; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (apply ksno_ite_false; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (refine ksno_ite (fun _ => ?_) (fun _ => ?_)))
  | (ev_last_head ArmFull.sailThrow; exact ksno_throwUndef)
  | (ev_last_head ArmFull.Functions.AArch64_SystemAccessTrap; exact ksno_trap _ _ (by decide) (by decide)))

macro "ksog_step" : tactic => `(tactic| first
  | ev_beta | ev_jp | ev_hyp
  | (ev_last_pstate_bind; refine ksog_bind_readPstate _ (fun _ _ _ => ?_))
  | (ev_last_head Bind.bind; first
      | (refine ksog_bind_read _ (ksr_of_kr (kr_pmcr_get _)) (fun _ => ?_))
      | (refine ksog_bind_read _ ?_ (fun _ => ?_); ksr_mrs_leaf)
      | (refine ksog_bind_read _ ?_ (fun _ => ?_); focus ((repeat' ksr_mrs_step); done)))
  | (ev_last_head ite; first
      | (apply ksog_ite_true; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (apply ksog_ite_false; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (refine ksog_ite _ (fun _ => ?_) (fun _ => ?_)))
  | (ev_last_head Pure.pure; exact ksog_pure _ _)
  | (ev_last_head ArmFull.sailThrow; exact ksog_of_ksno _ ksno_throwUndef)
  | (ev_last_head ArmFull.Functions.AArch64_SystemAccessTrap; exact ksog_of_ksno _ (ksno_trap _ _ (by decide) (by decide)))
  | (ev_last_head ArmFull.Functions.X_set; exact ksog_x_set _ _))

theorem autoGen_read_mpam1_el1_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 0#3 10#4 0#3 5#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 0#3 10#4 0#3 5#4 t =
      MPAM2_EL2_SysRegRead_8458d45c0c29ff85 el 3#2 0#3 10#4 0#3 5#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 0#3 10#4 0#3 5#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 0#3 10#4 0#3 5#4 t = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 0#3 10#4 0#3 5#4 t = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 0#3 10#4 0#3 5#4 t = pure true := rfl
    have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 0#3 10#4 0#3 5#4 t = pure true := rfl
    have hs5 : AArch64_AutoGen_SysRegRead__seg5 el 3#2 0#3 10#4 0#3 5#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg6 el 3#2 0#3 10#4 0#3 5#4 t u = (do MPAM2_EL2_SysRegRead_8458d45c0c29ff85 el 3#2 0#3 10#4 0#3 5#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg6
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, hs4, hs5, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases MPAM2_EL2_SysRegRead_8458d45c0c29ff85 el 3#2 0#3 10#4 0#3 5#4 t u <;> rfl
  rw [hfun]
  unfold MPAM2_EL2_SysRegRead_8458d45c0c29ff85
  repeat' (first | ksno_step | split)

theorem autoGen_read_mpam1_el12_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 5#3 10#4 0#3 5#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 5#3 10#4 0#3 5#4 t =
      MPAM1_EL1_SysRegRead_85039c69dab4c388 el 3#2 5#3 10#4 0#3 5#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 5#3 10#4 0#3 5#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 5#3 10#4 0#3 5#4 t = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 5#3 10#4 0#3 5#4 t = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 5#3 10#4 0#3 5#4 t = pure true := rfl
    have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 5#3 10#4 0#3 5#4 t = pure true := rfl
    have hs5 : AArch64_AutoGen_SysRegRead__seg5 el 3#2 5#3 10#4 0#3 5#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg6 el 3#2 5#3 10#4 0#3 5#4 t u = (do MPAM1_EL1_SysRegRead_85039c69dab4c388 el 3#2 5#3 10#4 0#3 5#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg6
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, hs4, hs5, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases MPAM1_EL1_SysRegRead_85039c69dab4c388 el 3#2 5#3 10#4 0#3 5#4 t u <;> rfl
  rw [hfun]
  unfold MPAM1_EL1_SysRegRead_85039c69dab4c388
  repeat' (first | ksno_step | split)

theorem autoGen_read_mpam2_el2_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 4#3 10#4 0#3 5#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 4#3 10#4 0#3 5#4 t =
      MPAM2_EL2_SysRegRead_f89d395320b0f023 el 3#2 4#3 10#4 0#3 5#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 4#3 10#4 0#3 5#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 4#3 10#4 0#3 5#4 t = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 4#3 10#4 0#3 5#4 t = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 4#3 10#4 0#3 5#4 t = pure true := rfl
    have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 4#3 10#4 0#3 5#4 t = pure true := rfl
    have hs5 : AArch64_AutoGen_SysRegRead__seg5 el 3#2 4#3 10#4 0#3 5#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg6 el 3#2 4#3 10#4 0#3 5#4 t u = (do MPAM2_EL2_SysRegRead_f89d395320b0f023 el 3#2 4#3 10#4 0#3 5#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg6
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, hs4, hs5, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases MPAM2_EL2_SysRegRead_f89d395320b0f023 el 3#2 4#3 10#4 0#3 5#4 t u <;> rfl
  rw [hfun]
  unfold MPAM2_EL2_SysRegRead_f89d395320b0f023
  repeat' (first | ksno_step | split)

theorem autoGen_read_pmbidr_el1_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 0#3 9#4 7#3 10#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 0#3 9#4 7#3 10#4 t =
      PMBIDR_EL1_SysRegRead_48dfa0662916d0ce el 3#2 0#3 9#4 7#3 10#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 0#3 9#4 7#3 10#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 0#3 9#4 7#3 10#4 t = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 0#3 9#4 7#3 10#4 t = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 0#3 9#4 7#3 10#4 t = pure true := rfl
    have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 0#3 9#4 7#3 10#4 t = pure true := rfl
    have hs5 : AArch64_AutoGen_SysRegRead__seg5 el 3#2 0#3 9#4 7#3 10#4 t = pure true := rfl
    have hs6 : AArch64_AutoGen_SysRegRead__seg6 el 3#2 0#3 9#4 7#3 10#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg7 el 3#2 0#3 9#4 7#3 10#4 t u = (do PMBIDR_EL1_SysRegRead_48dfa0662916d0ce el 3#2 0#3 9#4 7#3 10#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg7
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, hs4, hs5, hs6, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases PMBIDR_EL1_SysRegRead_48dfa0662916d0ce el 3#2 0#3 9#4 7#3 10#4 t u <;> rfl
  rw [hfun]
  exact ksno_of_el0_undef (SystemEl0Undefined.PMBIDR_EL1_SysRegRead_48dfa0662916d0ce_el0 el 3#2 0#3 9#4 7#3 10#4 t)

theorem autoGen_read_pmintenset_el1_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 0#3 9#4 1#3 14#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 0#3 9#4 1#3 14#4 t =
      PMINTENSET_EL1_SysRegRead_84b31efb21c9f5ab el 3#2 0#3 9#4 1#3 14#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 0#3 9#4 1#3 14#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 0#3 9#4 1#3 14#4 t = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 0#3 9#4 1#3 14#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg3 el 3#2 0#3 9#4 1#3 14#4 t u = (do PMINTENSET_EL1_SysRegRead_84b31efb21c9f5ab el 3#2 0#3 9#4 1#3 14#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg3
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases PMINTENSET_EL1_SysRegRead_84b31efb21c9f5ab el 3#2 0#3 9#4 1#3 14#4 t u <;> rfl
  rw [hfun]
  exact ksno_of_el0_undef (SystemEl0Undefined.PMINTENSET_EL1_SysRegRead_84b31efb21c9f5ab_el0 el 3#2 0#3 9#4 1#3 14#4 t)

theorem autoGen_read_pmintenclr_el1_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 0#3 9#4 2#3 14#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 0#3 9#4 2#3 14#4 t =
      PMINTENCLR_EL1_SysRegRead_fb98bdd5aa053775 el 3#2 0#3 9#4 2#3 14#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 0#3 9#4 2#3 14#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 0#3 9#4 2#3 14#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg2 el 3#2 0#3 9#4 2#3 14#4 t u = (do PMINTENCLR_EL1_SysRegRead_fb98bdd5aa053775 el 3#2 0#3 9#4 2#3 14#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg2
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases PMINTENCLR_EL1_SysRegRead_fb98bdd5aa053775 el 3#2 0#3 9#4 2#3 14#4 t u <;> rfl
  rw [hfun]
  exact ksno_of_el0_undef (SystemEl0Undefined.PMINTENCLR_EL1_SysRegRead_fb98bdd5aa053775_el0 el 3#2 0#3 9#4 2#3 14#4 t)

theorem autoGen_read_isr_el1_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 0#3 12#4 0#3 1#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 0#3 12#4 0#3 1#4 t =
      ISR_EL1_SysRegRead_9452dc797f0bae53 el 3#2 0#3 12#4 0#3 1#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 0#3 12#4 0#3 1#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 0#3 12#4 0#3 1#4 t = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 0#3 12#4 0#3 1#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg3 el 3#2 0#3 12#4 0#3 1#4 t u = (do ISR_EL1_SysRegRead_9452dc797f0bae53 el 3#2 0#3 12#4 0#3 1#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg3
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases ISR_EL1_SysRegRead_9452dc797f0bae53 el 3#2 0#3 12#4 0#3 1#4 t u <;> rfl
  rw [hfun]
  exact ksno_of_el0_undef (SystemEl0Undefined.ISR_EL1_SysRegRead_9452dc797f0bae53_el0 el 3#2 0#3 12#4 0#3 1#4 t)

theorem autoGen_read_ccsidr_el1_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 1#3 0#4 0#3 0#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 1#3 0#4 0#3 0#4 t =
      CCSIDR_EL1_SysRegRead_5f1582fb2f446af0 el 3#2 1#3 0#4 0#3 0#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 1#3 0#4 0#3 0#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 1#3 0#4 0#3 0#4 t = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 1#3 0#4 0#3 0#4 t = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 1#3 0#4 0#3 0#4 t = pure true := rfl
    have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 1#3 0#4 0#3 0#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg5 el 3#2 1#3 0#4 0#3 0#4 t u = (do CCSIDR_EL1_SysRegRead_5f1582fb2f446af0 el 3#2 1#3 0#4 0#3 0#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg5
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, hs4, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases CCSIDR_EL1_SysRegRead_5f1582fb2f446af0 el 3#2 1#3 0#4 0#3 0#4 t u <;> rfl
  rw [hfun]
  unfold CCSIDR_EL1_SysRegRead_5f1582fb2f446af0
  repeat' (first | ksno_step | split)

theorem autoGen_read_ccsidr2_el1_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 1#3 0#4 2#3 0#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 1#3 0#4 2#3 0#4 t =
      CCSIDR2_EL1_SysRegRead_7161997c851583ee el 3#2 1#3 0#4 2#3 0#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 1#3 0#4 2#3 0#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 1#3 0#4 2#3 0#4 t = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 1#3 0#4 2#3 0#4 t = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 1#3 0#4 2#3 0#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg4 el 3#2 1#3 0#4 2#3 0#4 t u = (do CCSIDR2_EL1_SysRegRead_7161997c851583ee el 3#2 1#3 0#4 2#3 0#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg4
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases CCSIDR2_EL1_SysRegRead_7161997c851583ee el 3#2 1#3 0#4 2#3 0#4 t u <;> rfl
  rw [hfun]
  unfold CCSIDR2_EL1_SysRegRead_7161997c851583ee
  repeat' (first | ksno_step | split)

theorem autoGen_read_erxfr_el1_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 0#3 5#4 0#3 4#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 0#3 5#4 0#3 4#4 t =
      ERXFR_EL1_SysRegRead_f8186cd7f820b3af el 3#2 0#3 5#4 0#3 4#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 0#3 5#4 0#3 4#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 0#3 5#4 0#3 4#4 t = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 0#3 5#4 0#3 4#4 t = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 0#3 5#4 0#3 4#4 t = pure true := rfl
    have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 0#3 5#4 0#3 4#4 t = pure true := rfl
    have hs5 : AArch64_AutoGen_SysRegRead__seg5 el 3#2 0#3 5#4 0#3 4#4 t = pure true := rfl
    have hs6 : AArch64_AutoGen_SysRegRead__seg6 el 3#2 0#3 5#4 0#3 4#4 t = pure true := rfl
    have hs7 : AArch64_AutoGen_SysRegRead__seg7 el 3#2 0#3 5#4 0#3 4#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg8 el 3#2 0#3 5#4 0#3 4#4 t u = (do ERXFR_EL1_SysRegRead_f8186cd7f820b3af el 3#2 0#3 5#4 0#3 4#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg8
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases ERXFR_EL1_SysRegRead_f8186cd7f820b3af el 3#2 0#3 5#4 0#3 4#4 t u <;> rfl
  rw [hfun]
  unfold ERXFR_EL1_SysRegRead_f8186cd7f820b3af
  repeat' (first | ksno_step | split)

theorem autoGen_read_dbgauthstatus_el1_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 2#2 0#3 7#4 6#3 14#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 2#2 0#3 7#4 6#3 14#4 t =
      DBGAUTHSTATUS_EL1_SysRegRead_d85001e86a493d96 el 2#2 0#3 7#4 6#3 14#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 2#2 0#3 7#4 6#3 14#4 t = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 2#2 0#3 7#4 6#3 14#4 t = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 2#2 0#3 7#4 6#3 14#4 t = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 2#2 0#3 7#4 6#3 14#4 t = pure true := rfl
    have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 2#2 0#3 7#4 6#3 14#4 t = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg5 el 2#2 0#3 7#4 6#3 14#4 t u = (do DBGAUTHSTATUS_EL1_SysRegRead_d85001e86a493d96 el 2#2 0#3 7#4 6#3 14#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg5
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, hs4, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases DBGAUTHSTATUS_EL1_SysRegRead_d85001e86a493d96 el 2#2 0#3 7#4 6#3 14#4 t u <;> rfl
  rw [hfun]
  unfold DBGAUTHSTATUS_EL1_SysRegRead_d85001e86a493d96
  repeat' (first | ksno_step | split)

theorem autoGen_read_hcr_el2_noOk (el : BitVec 2) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 3#2 4#3 1#4 0#3 1#4 t) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 4#3 1#4 0#3 1#4 t =
      HCR_EL2_SysRegRead_5224f361c75e16cb el 3#2 4#3 1#4 0#3 1#4 t := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hhit : AArch64_AutoGen_SysRegRead__seg0 el 3#2 4#3 1#4 0#3 1#4 t u = (do HCR_EL2_SysRegRead_5224f361c75e16cb el 3#2 4#3 1#4 0#3 1#4 t; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg0
      exact seg_ite_true rfl rfl
    simp only [bind, EStateM.bind, hhit]
    cases HCR_EL2_SysRegRead_5224f361c75e16cb el 3#2 4#3 1#4 0#3 1#4 t u <;> rfl
  rw [hfun]
  exact ksno_of_el0_undef (SystemEl0Undefined.HCR_EL2_SysRegRead_5224f361c75e16cb_el0 el 3#2 4#3 1#4 0#3 1#4 t)

theorem autoGen_read_pmcr_el0_onlyGpr (el : BitVec 2) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 0#3 12#4 t.toNat) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 0#3 12#4 t.toNat =
      PMCR_EL0_SysRegRead_e26571c3d63ff1ee el 3#2 3#3 9#4 0#3 12#4 t.toNat := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 9#4 0#3 12#4 t.toNat = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 9#4 0#3 12#4 t.toNat = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 9#4 0#3 12#4 t.toNat = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 9#4 0#3 12#4 t.toNat = pure true := rfl
    have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 3#3 9#4 0#3 12#4 t.toNat = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg5 el 3#2 3#3 9#4 0#3 12#4 t.toNat u = (do PMCR_EL0_SysRegRead_e26571c3d63ff1ee el 3#2 3#3 9#4 0#3 12#4 t.toNat; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg5
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, hs4, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases PMCR_EL0_SysRegRead_e26571c3d63ff1ee el 3#2 3#3 9#4 0#3 12#4 t.toNat u <;> rfl
  rw [hfun]
  unfold PMCR_EL0_SysRegRead_e26571c3d63ff1ee
  repeat' (first | ksog_step | split)

theorem autoGen_read_pmcntenset_el0_onlyGpr (el : BitVec 2) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 1#3 12#4 t.toNat) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 1#3 12#4 t.toNat =
      PMCNTENSET_EL0_SysRegRead_4d90af887d9c8c94 el 3#2 3#3 9#4 1#3 12#4 t.toNat := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 9#4 1#3 12#4 t.toNat = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 9#4 1#3 12#4 t.toNat = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 9#4 1#3 12#4 t.toNat = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 9#4 1#3 12#4 t.toNat = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg4 el 3#2 3#3 9#4 1#3 12#4 t.toNat u = (do PMCNTENSET_EL0_SysRegRead_4d90af887d9c8c94 el 3#2 3#3 9#4 1#3 12#4 t.toNat; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg4
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases PMCNTENSET_EL0_SysRegRead_4d90af887d9c8c94 el 3#2 3#3 9#4 1#3 12#4 t.toNat u <;> rfl
  rw [hfun]
  unfold PMCNTENSET_EL0_SysRegRead_4d90af887d9c8c94
  repeat' (first | ksog_step | split)

theorem autoGen_read_pmcntenclr_el0_onlyGpr (el : BitVec 2) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 2#3 12#4 t.toNat) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 2#3 12#4 t.toNat =
      PMCNTENCLR_EL0_SysRegRead_9c63b37a1be89728 el 3#2 3#3 9#4 2#3 12#4 t.toNat := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 9#4 2#3 12#4 t.toNat = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 9#4 2#3 12#4 t.toNat = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 9#4 2#3 12#4 t.toNat = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 9#4 2#3 12#4 t.toNat = pure true := rfl
    have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 3#3 9#4 2#3 12#4 t.toNat = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg5 el 3#2 3#3 9#4 2#3 12#4 t.toNat u = (do PMCNTENCLR_EL0_SysRegRead_9c63b37a1be89728 el 3#2 3#3 9#4 2#3 12#4 t.toNat; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg5
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, hs4, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases PMCNTENCLR_EL0_SysRegRead_9c63b37a1be89728 el 3#2 3#3 9#4 2#3 12#4 t.toNat u <;> rfl
  rw [hfun]
  unfold PMCNTENCLR_EL0_SysRegRead_9c63b37a1be89728
  repeat' (first | ksog_step | split)

theorem autoGen_read_pmovsclr_el0_onlyGpr (el : BitVec 2) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 3#3 12#4 t.toNat) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 3#3 12#4 t.toNat =
      PMOVSCLR_EL0_SysRegRead_c99057064f1c4d43 el 3#2 3#3 9#4 3#3 12#4 t.toNat := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hhit : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 9#4 3#3 12#4 t.toNat u = (do PMOVSCLR_EL0_SysRegRead_c99057064f1c4d43 el 3#2 3#3 9#4 3#3 12#4 t.toNat; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg0
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [bind, EStateM.bind, hhit]
    cases PMOVSCLR_EL0_SysRegRead_c99057064f1c4d43 el 3#2 3#3 9#4 3#3 12#4 t.toNat u <;> rfl
  rw [hfun]
  unfold PMOVSCLR_EL0_SysRegRead_c99057064f1c4d43
  repeat' (first | ksog_step | split)

theorem autoGen_read_pmovsset_el0_onlyGpr (el : BitVec 2) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 3#3 14#4 t.toNat) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 3#3 14#4 t.toNat =
      PMOVSSET_EL0_SysRegRead_6d3f79f9beba4196 el 3#2 3#3 9#4 3#3 14#4 t.toNat := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 9#4 3#3 14#4 t.toNat = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 9#4 3#3 14#4 t.toNat = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 9#4 3#3 14#4 t.toNat = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 9#4 3#3 14#4 t.toNat u = (do PMOVSSET_EL0_SysRegRead_6d3f79f9beba4196 el 3#2 3#3 9#4 3#3 14#4 t.toNat; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg3
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases PMOVSSET_EL0_SysRegRead_6d3f79f9beba4196 el 3#2 3#3 9#4 3#3 14#4 t.toNat u <;> rfl
  rw [hfun]
  unfold PMOVSSET_EL0_SysRegRead_6d3f79f9beba4196
  repeat' (first | ksog_step | split)

theorem autoGen_read_pmxevtyper_el0_onlyGpr (el : BitVec 2) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 1#3 13#4 t.toNat) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 1#3 13#4 t.toNat =
      PMXEVTYPER_EL0_SysRegRead_822f8e38c465529c el 3#2 3#3 9#4 1#3 13#4 t.toNat := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 9#4 1#3 13#4 t.toNat = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 9#4 1#3 13#4 t.toNat = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 9#4 1#3 13#4 t.toNat = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 9#4 1#3 13#4 t.toNat = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg4 el 3#2 3#3 9#4 1#3 13#4 t.toNat u = (do PMXEVTYPER_EL0_SysRegRead_822f8e38c465529c el 3#2 3#3 9#4 1#3 13#4 t.toNat; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg4
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases PMXEVTYPER_EL0_SysRegRead_822f8e38c465529c el 3#2 3#3 9#4 1#3 13#4 t.toNat u <;> rfl
  rw [hfun]
  unfold PMXEVTYPER_EL0_SysRegRead_822f8e38c465529c
  repeat' (first | ksog_step | split)

theorem autoGen_read_pmxevcntr_el0_onlyGpr (el : BitVec 2) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 2#3 13#4 t.toNat) := by
  have hfun : AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 2#3 13#4 t.toNat =
      PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97 el 3#2 3#3 9#4 2#3 13#4 t.toNat := by
    funext u
    unfold AArch64_AutoGen_SysRegRead
    have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 9#4 2#3 13#4 t.toNat = pure true := rfl
    have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 9#4 2#3 13#4 t.toNat = pure true := rfl
    have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 9#4 2#3 13#4 t.toNat = pure true := rfl
    have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 9#4 2#3 13#4 t.toNat = pure true := rfl
    have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 3#3 9#4 2#3 13#4 t.toNat = pure true := rfl
    have hhit : AArch64_AutoGen_SysRegRead__seg5 el 3#2 3#3 9#4 2#3 13#4 t.toNat u = (do PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97 el 3#2 3#3 9#4 2#3 13#4 t.toNat; pure false) u := by
      unfold AArch64_AutoGen_SysRegRead__seg5
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      refine seg_ite_false rfl ?_
      exact seg_ite_true rfl rfl
    simp only [hs0, hs1, hs2, hs3, hs4, pure_bind, ite_true]
    simp only [bind, EStateM.bind, hhit]
    cases PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97 el 3#2 3#3 9#4 2#3 13#4 t.toNat u <;> rfl
  rw [hfun]
  unfold PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97
  repeat' (first | ksog_step | split)

private theorem autoGen_read_pmxevcntr_el0_sel (el : BitVec 2) (t : BitVec 5) (s : State)
    (ctx : SysEl0Ctx s.regs) (hfgt : featureAt s.regs .FEAT_FGT = true) :
    match AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 2#3 13#4 t.toNat s with
    | .ok () u => OnlyGprAt t s.regs u.regs ∧ BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get u.regs)) < 31
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False := by
  by_cases hsel : BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)) < 31
  · have h := autoGen_read_pmxevcntr_el0_onlyGpr el t s ctx
    cases o : AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 2#3 13#4 t.toNat s with
    | ok a u =>
      rw [o] at h
      exact ⟨h, by rw [onlyGpr_pmselr t s.regs u.regs h]; exact hsel⟩
    | error e u => rw [o] at h; cases e <;> exact h
  · have hge : (BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)) ≥b 31) = true := by
      simp only [decide_eq_true_eq]; omega
    have hfun : AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 2#3 13#4 t.toNat s =
        PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97 el 3#2 3#3 9#4 2#3 13#4 t.toNat s := by
      unfold AArch64_AutoGen_SysRegRead
      have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 9#4 2#3 13#4 t.toNat = pure true := rfl
      have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 9#4 2#3 13#4 t.toNat = pure true := rfl
      have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 9#4 2#3 13#4 t.toNat = pure true := rfl
      have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 9#4 2#3 13#4 t.toNat = pure true := rfl
      have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 3#3 9#4 2#3 13#4 t.toNat = pure true := rfl
      have hhit : AArch64_AutoGen_SysRegRead__seg5 el 3#2 3#3 9#4 2#3 13#4 t.toNat s =
          (do PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97 el 3#2 3#3 9#4 2#3 13#4 t.toNat; pure false) s := by
        unfold AArch64_AutoGen_SysRegRead__seg5
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        refine seg_ite_false rfl ?_
        exact seg_ite_true rfl rfl
      simp only [hs0, hs1, hs2, hs3, hs4, pure_bind, ite_true]
      simp only [bind, EStateM.bind, hhit]
      cases PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97 el 3#2 3#3 9#4 2#3 13#4 t.toNat s <;> rfl
    rw [hfun]
    have hread : ∀ {α : Type} {m : SailM α} {k : α → SailM Unit} {u : State}
        (hm : KeepsEl0Read m) (hu : u.regs = s.regs)
        (hk : ∀ a w, w.regs = s.regs →
          match k a w with
          | .ok () v => OnlyGprAt t s.regs v.regs ∧ BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get v.regs)) < 31
          | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
          | .error _ _ => False),
        match (m >>= k) u with
        | .ok () v => OnlyGprAt t s.regs v.regs ∧ BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get v.regs)) < 31
        | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
        | .error _ _ => False := by
      intro α m k u hm hu hk
      have h1 := hm u (hu.symm ▸ ctx.el0) (hu.symm ▸ ctx.a64)
      cases o : m u with
      | ok a w => rw [o] at h1; simp only [bind, EStateM.bind, o]; exact hk a w (h1.trans hu)
      | error e w => rw [o] at h1; simp only [bind, EStateM.bind, o]; cases e <;> exact h1
    unfold PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97
    refine hread (kr_readReg _) rfl fun _ u1 hu1 => ?_
    refine hread kr_edscr_read hu1 fun _ u2 hu2 => ?_
    refine hread (kr_readReg _) hu2 fun _ u3 hu3 => ?_
    refine hread (kr_readReg _) hu3 fun _ u4 hu4 => ?_
    refine hread (kr_readReg _) hu4 fun _ u5 hu5 => ?_
    refine hread (kr_readReg _) hu5 fun _ u6 hu6 => ?_
    refine hread (kr_readReg _) hu6 fun _ u7 hu7 => ?_
    simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, Register.PMSELR_EL0, hu7, hge, ite_true]
    have hfgt_run : IsFeatureImplemented Feature.FEAT_FGT u7 = .ok true u7 := by
      rw [IsaWitness.Std.feature_run, hu7, hfgt]
    rw [hfgt_run]
    simp only [ite_true, sailThrow, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
    exact Or.inl rfl


end IsaWitness.Std.UserView.Decode
end
