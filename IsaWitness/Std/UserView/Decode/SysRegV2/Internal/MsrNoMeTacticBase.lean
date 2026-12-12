/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import IsaWitness.Std.Arch.Shadow.DebugLimit


public section

/-! Family-agnostic EL0 system-register execution context (`SysEl0Ctx`), PMU/Debug helper lemmas,
and the O(n) join-point closure tactic `ks_step_no_unfold_v2` for `KeepsSysEl0`. -/

open Lean Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Shadow

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false





theorem ksr_of_kr {α : Type} {m : SailM α} (hm : KeepsEl0Read m) : KeepsSysEl0Read m :=
  fun s ctx => hm s ctx.el0 ctx.a64

theorem el0UserOK_of_ku {α : Type} {m : SailM α} (hm : KeepsEl0User m) (s' t : State)
    (h0 : t.regs.PSTATE.EL = 0#2) (hn : t.regs.PSTATE.nRW = 0#1) : El0UserOK s' (m t) := by
  have h := hm t h0 hn
  cases o : m t with
  | ok a u => rw [o] at h; exact h
  | error e u => rw [o] at h; exact h.elim

theorem kse_of_ku {α : Type} {m : SailM α} (hm : KeepsEl0User m) : KeepsSysEl0 m :=
  fun s ctx => el0UserOK_of_ku hm s s ctx.el0 ctx.a64

theorem kse_of_ksr {α : Type} {m : SailM α} (hm : KeepsSysEl0Read m) : KeepsSysEl0 m := by
  intro s ctx
  have h := hm s ctx
  cases o : m s with
  | ok a t => rw [o] at h; simp only [El0UserOK]; rw [h.regs]; exact ⟨ctx.el0, ctx.a64⟩
  | error e t => rw [o] at h; cases e <;> exact h

theorem kse_of_el0_undef {α : Type} {m : SailM α}
    (h : ∀ s, s.regs.PSTATE.EL = 0#2 → m s = .error (.User (.Error_Undefined ())) s) :
    KeepsSysEl0 m := by
  intro s ctx; rw [h s ctx.el0]; exact Or.inl ⟨rfl, sameRMTL_refl s⟩

theorem kse_pure {α : Type} (a : α) : KeepsSysEl0 (pure a : SailM α) :=
  kse_of_ku (ku_pure a)

theorem kse_throwUndef {α : Type} : KeepsSysEl0 (sailThrow (.Error_Undefined ()) : SailM α) :=
  kse_of_ksr (ksr_of_kr kr_throwUndef)

theorem ksr_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsSysEl0Read m) (hk : ∀ a, KeepsSysEl0Read (k a)) : KeepsSysEl0Read (m >>= k) := by
  intro s ctx
  have h1 := hm s ctx
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    have h2 := hk a t (SysEl0Ctx.of_same h1 ctx)
    cases o2 : k a t with
    | ok b u => rw [o2] at h2; exact h1.trans h2
    | error e u => rw [o2] at h2; cases e <;> first | exact ErrV2.of_same h1 h2 | exact h2
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem ksr_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsSysEl0Read a) (hb : ¬ c → KeepsSysEl0Read b) : KeepsSysEl0Read (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem kse_bind_read {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsSysEl0Read m) (hk : ∀ a, KeepsSysEl0 (k a)) : KeepsSysEl0 (m >>= k) := by
  intro s ctx
  have h1 := hm s ctx
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    exact El0UserOK.of_same h1 (hk a t (SysEl0Ctx.of_same h1 ctx))
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem kse_bind_dbg {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsSysEl0Dbg m) (hk : ∀ a, KeepsSysEl0 (k a)) : KeepsSysEl0 (m >>= k) := by
  intro s ctx
  have h1 := hm s ctx.el0 ctx.a64 ctx.dbg
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    exact El0UserOK.of_sameL h1.1 (hk a t (ctx.of_sameL h1.1 h1.2))
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem kse_bind_user {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0User m) (hk : ∀ a, KeepsEl0User (k a)) : KeepsSysEl0 (m >>= k) :=
  kse_of_ku (ku_bind hm hk)

theorem kse_bind_readPstate {α : Type} {k : ProcState → SailM α}
    (hk : ∀ p : ProcState, p.EL = 0#2 → p.nRW = 0#1 → KeepsSysEl0 (k p)) :
    KeepsSysEl0 (readReg Register.PSTATE >>= k) := by
  intro s ctx
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, Std.pstate_get]
  exact hk s.regs.PSTATE ctx.el0 ctx.a64 s ctx

theorem kse_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsSysEl0 a) (hb : ¬ c → KeepsSysEl0 b) : KeepsSysEl0 (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem kse_ite_true {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (hc : c) (ha : KeepsSysEl0 a) : KeepsSysEl0 (if c then a else b) := by
  simpa only [ite_eq_left hc] using ha

theorem kse_ite_false {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (hc : ¬ c) (hb : KeepsSysEl0 b) : KeepsSysEl0 (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

theorem kse_dite {α : Type} {c : Prop} [Decidable c] {a : c → SailM α} {b : ¬ c → SailM α}
    (ha : ∀ h, KeepsSysEl0 (a h)) (hb : ∀ h, KeepsSysEl0 (b h)) :
    KeepsSysEl0 (if h : c then a h else b h) := by
  by_cases h : c
  · simpa only [dite_eq_left h] using ha h
  · simpa only [dite_eq_right h] using hb h

theorem kse_trap (target : BitVec 2) (ec : Int)
    (ht : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) :
    KeepsSysEl0 (AArch64_SystemAccessTrap target ec) :=
  fun s ctx => by
    obtain ⟨t, hrun⟩ := ctx.trapOK target ec s (sameRMTL_refl s) ⟨ht, hec⟩ (fun _ => ctx.el2)
    simp only [El0UserOK, hrun]
    exact Or.inr ⟨rfl, target, ec, s, sameRMTL_refl s, ⟨ht, hec⟩, hrun⟩

/-! ### `KeepsEl0Read` step tactic and PMU helpers -/

theorem kr_seqRight {α β : Type} {m : SailM α} {k : SailM β}
    (hm : KeepsEl0Read m) (hk : KeepsEl0Read k) : KeepsEl0Read (m *> k) :=
  kr_bind hm fun _ => hk

theorem kr_undef_range (ℓ : ChoiceLabel) (lo hi : Int) (h : lo ≤ hi) :
    KeepsEl0Read (undefined_range_at ℓ lo hi) := by
  unfold undefined_range_at PreSail.undefined_range_at
  simp only [ite_eq_left h]
  exact kr_bind (kr_chooseAt _ _) fun _ => kr_pure _

theorem kr_internal_pick_cons {α : Type} (ℓ : ChoiceLabel) (a : α) (xs : List α) :
    KeepsEl0Read (internal_pick_at ℓ (a :: xs)) := by
  unfold internal_pick_at PreSail.internal_pick_at
  exact kr_bind (kr_chooseAt _ _) fun _ => kr_pure _

macro "kr_step_no_unfold_v2" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine kr_bind ?_ (fun _ => ?_))
  | (ev_head SeqRight.seqRight; refine kr_seqRight ?_ ?_)
  | (ev_head Functor.map; refine kr_map _ ?_)
  | (ev_head ite; refine kr_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact kr_pure _)
  | (ev_head ArmFull.readReg; exact kr_readReg _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact kr_readReg _)
  | (ev_head ArmFull.occLabel; exact kr_occLabel _)
  | (ev_head ArmFull.undefined_bool_at; exact kr_undef_bool _)
  | (ev_head ArmFull.undefined_int_at; exact kr_undef_int _)
  | (ev_head ArmFull.undefined_bitvector_at; exact kr_undef_bv _ _)
  | (ev_head ArmFull.internal_pick_at; exact kr_internal_pick_cons _ _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; exact kr_internal_pick_cons _ _ _)
  | (ev_head ArmFull.Functions.EL2Enabled; exact kr_el2Enabled)
  | (ev_head ArmFull.Functions.HaveEL; exact kr_haveEL _)
  | (ev_head ArmFull.Functions.HaveFeatHPMN0; exact kr_haveFeatHPMN0)
  | (ev_head ArmFull.Functions.IsFeatureImplemented; exact kr_isFeatureImplemented _))

theorem ksr_isCurrentSecurityState (ss : SecurityState) : KeepsSysEl0Read (IsCurrentSecurityState ss) := by
  intro s ctx
  have h := kr_isCurrentSecurityState_at ss s ctx.el0 ctx.noRme
  cases o : IsCurrentSecurityState ss s with
  | ok a t => rw [o] at h; exact h
  | error e t => rw [o] at h; cases e <;> exact h

theorem ksr_icc_sre_el1_read : KeepsSysEl0Read (ICC_SRE_EL1_read ()) := by
  intro s ctx
  have h := kr_icc_sre_el1_read_at s ctx.el0 ctx.noRme
  cases o : ICC_SRE_EL1_read () s with
  | ok a t => rw [o] at h; exact h
  | error e t => rw [o] at h; cases e <;> exact h

theorem getNumEventCounters_eq :
    GetNumEventCounters () = (readReg Register.NUM_PMU_COUNTERS : SailM Int) := by
  unfold GetNumEventCounters __IMPDEF_integer ImpDefInt
  simp (config := {decide := true}) only [ite_false, ite_true]

theorem kr_constrainUnpredictableInteger (lo hi : Int) (w : Unpredictable) (h : lo ≤ hi) :
    KeepsEl0Read (ConstrainUnpredictableInteger lo hi w) := by
  unfold ConstrainUnpredictableInteger undefined_Constraint
  have hok : (lo ≤b hi) = true := by simp only [decide_eq_true_eq]; exact h
  refine kr_bind (kr_assert _ _ hok) fun _ => ?_
  repeat' (first
    | kr_step_no_unfold_v2
    | (ev_head ArmFull.undefined_range_at; first
        | exact kr_undef_range _ _ _ h
        | exact kr_undef_range _ _ _ (by decide))
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact kr_chooseAt _ _))

theorem ksr_bind_read_numPmu {α : Type} {k : Int → SailM α}
    (hk : ∀ n, 0 ≤ n → n ≤ 31 → KeepsSysEl0Read (k n)) :
    KeepsSysEl0Read (readReg Register.NUM_PMU_COUNTERS >>= k) := by
  intro s ctx
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply]
  exact hk (Register.NUM_PMU_COUNTERS.get s.regs) ctx.pmu.1 ctx.pmu.2 s ctx

theorem ksr_getNumEventCountersAccessible : KeepsSysEl0Read (AArch64_GetNumEventCountersAccessible ()) := by
  unfold AArch64_GetNumEventCountersAccessible
  rw [getNumEventCounters_eq]
  refine ksr_bind (ksr_of_kr (kr_bind (kr_occLabel _) fun _ => kr_undef_int _)) fun _ => ?_
  refine ksr_bind_read_numPmu fun n hn0 _ => ksr_of_kr ?_
  repeat' (first
    | kr_step_no_unfold_v2
    | (ev_head ArmFull.Functions.ConstrainUnpredictableInteger;
        exact kr_constrainUnpredictableInteger 0 n _ hn0)
    | split)

end IsaWitness.Std.UserView.Decode.V2
end
