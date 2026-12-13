/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrNoMeHelpers
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.El0User
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrNoMeHelpers
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Shadow.DebugLimit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Shadow.DebugLimit.Defs
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! Family-agnostic EL0 system-register execution context (`SysEl0Ctx`), PMU/Debug helper lemmas,
and the O(n) join-point closure tactic `ks_step_no_unfold` for `KeepsSysEl0`. -/

open Lean Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Shadow

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

/-- Family-agnostic EL0 system-register execution context. Every field is a standard `Std`
architectural predicate discharged in `Chip` (e.g. `Chip.GB10` from `MatchesChipFull` +
`UserReady` + `SystemTrapLiveness`). -/
structure SysEl0Ctx (r : Regs) : Prop where
  el0 : r.PSTATE.EL = 0#2
  a64 : r.PSTATE.nRW = 0#1
  noRme : featureAt r .FEAT_RME = false
  pmu : PmuCountersWellFormed r
  dbg : DebugResourcesWellFormed r
  trapOK : SysTrapSafeAt r

/-- Read-only preservation under `SysEl0Ctx`: registers unchanged, errors strictly `Undefined` or
    `ExceptionTaken`. -/
def KeepsSysEl0Read {α : Type} (m : SailM α) : Prop :=
  ∀ s, SysEl0Ctx s.regs →
    match m s with
    | .ok _ t => t.regs = s.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

/-- Debug-init preservation: preserves `PSTATE` and `DebugResourcesWellFormed` (used by
`EffectiveMDSELR_EL1_BANK` inside `DBGBCR`/`DBGBVR`/`DBGWCR`/`DBGWVR` before EL0 Undefined). -/
def KeepsSysEl0Dbg {α : Type} (m : SailM α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → DebugResourcesWellFormed s.regs →
    match m s with
    | .ok _ t => t.regs.PSTATE = s.regs.PSTATE ∧ DebugResourcesWellFormed t.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

/-- Full EL0 system-op safety under `SysEl0Ctx`: gives `El0UserOK` (hence `NoME`, `NoSee`,
    `AvoidsSErrorAt`). -/
def KeepsSysEl0 {α : Type} (m : SailM α) : Prop :=
  ∀ s, SysEl0Ctx s.regs → El0UserOK (m s)

theorem ksr_of_kr {α : Type} {m : SailM α} (hm : KeepsEl0Read m) : KeepsSysEl0Read m :=
  fun s ctx => hm s ctx.el0 ctx.a64

theorem kse_of_ku {α : Type} {m : SailM α} (hm : KeepsEl0User m) : KeepsSysEl0 m :=
  fun s ctx => hm s ctx.el0 ctx.a64

theorem kse_of_ksr {α : Type} {m : SailM α} (hm : KeepsSysEl0Read m) : KeepsSysEl0 m := by
  intro s ctx
  have h := hm s ctx
  cases o : m s with
  | ok a t => rw [o] at h; simp only [El0UserOK, h]; exact ⟨ctx.el0, ctx.a64⟩
  | error e t => rw [o] at h; cases e <;> exact h

theorem kse_of_el0_undef {α : Type} {m : SailM α}
    (h : ∀ s, s.regs.PSTATE.EL = 0#2 → m s = .error (.User (.Error_Undefined ())) s) :
    KeepsSysEl0 m := by
  intro s ctx; rw [h s ctx.el0]; exact Or.inl rfl

theorem kse_pure {α : Type} (a : α) : KeepsSysEl0 (pure a : SailM α) :=
  kse_of_ku (ku_pure a)

theorem ku_throwUndef {α : Type} : KeepsEl0User (sailThrow (.Error_Undefined ()) : SailM α) :=
  fun _ _ _ => Or.inl rfl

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
    have h2 := hk a t (h1.symm ▸ ctx)
    cases o2 : k a t with
    | ok b u => rw [o2] at h2; exact h2.trans h1
    | error e u => rw [o2] at h2; cases e <;> exact h2
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem ksr_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsSysEl0Read a) (hb : ¬ c → KeepsSysEl0Read b) : KeepsSysEl0Read
        (if c then a else b) :=
      by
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
    exact hk a t (h1.symm ▸ ctx)
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem kse_bind_dbg {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsSysEl0Dbg m) (hk : ∀ a, KeepsEl0User (k a)) : KeepsSysEl0 (m >>= k) := by
  intro s ctx
  have h1 := hm s ctx.el0 ctx.a64 ctx.dbg
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    exact hk a t (h1.1 ▸ ctx.el0) (h1.1 ▸ ctx.a64)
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
  fun s ctx => ctx.trapOK target ec s rfl ht hec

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

macro "kr_step_no_unfold" : tactic => `(tactic| first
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

theorem ksr_isCurrentSecurityState (ss : SecurityState) : KeepsSysEl0Read
    (IsCurrentSecurityState ss) :=
  by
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
    | kr_step_no_unfold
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

theorem ksr_getNumEventCountersAccessible : KeepsSysEl0Read
    (AArch64_GetNumEventCountersAccessible ()) :=
  by
  unfold AArch64_GetNumEventCountersAccessible
  rw [getNumEventCounters_eq]
  refine ksr_bind (ksr_of_kr (kr_bind (kr_occLabel _) fun _ => kr_undef_int _)) fun _ => ?_
  refine ksr_bind_read_numPmu fun n hn0 _ => ksr_of_kr ?_
  repeat' (first
    | kr_step_no_unfold
    | (ev_head ArmFull.Functions.ConstrainUnpredictableInteger;
        exact kr_constrainUnpredictableInteger 0 n _ hn0)
    | split)

/-! ### `KeepsSysEl0Dbg` for `C27cEnsureDebugConfig` and `EffectiveMDSELR_EL1_BANK` -/

theorem ksd_of_kr {α : Type} {m : SailM α} (hm : KeepsEl0Read m) : KeepsSysEl0Dbg m := by
  intro s h0 hn hd
  have h := hm s h0 hn
  cases o : m s with
  | ok a t => rw [o] at h; exact ⟨congrArg Regs.PSTATE h, h ▸ hd⟩
  | error e t => rw [o] at h; cases e <;> exact h

theorem ksd_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsSysEl0Dbg m) (hk : ∀ a, KeepsSysEl0Dbg (k a)) : KeepsSysEl0Dbg (m >>= k) := by
  intro s h0 hn hd
  have h1 := hm s h0 hn hd
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    have h2 := hk a t (h1.1 ▸ h0) (h1.1 ▸ hn) h1.2
    cases o2 : k a t with
    | ok b u => rw [o2] at h2; exact ⟨h2.1.trans h1.1, h2.2⟩
    | error e u => rw [o2] at h2; cases e <;> exact h2
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem ksd_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsSysEl0Dbg a) (hb : ¬ c → KeepsSysEl0Dbg b) : KeepsSysEl0Dbg (if c then a else b)
        :=
      by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem draw_range_toNatChecked (n : Nat) (lo hi : Int) (hlo0 : 0 ≤ lo) (hle : lo ≤ hi)
    (s : State) :
    ∃ v : Nat, ∃ t : State,
      (do
        let l ← occLabel n
        (fun x => Sail.Int.toNatChecked x) <$> ((undefined_range_at l lo hi) : SailM Int)) s = .ok v
        t ∧
      t.regs = s.regs ∧ lo ≤ (v : Int) ∧ (v : Int) ≤ hi := by
  let s1 := bumpState n s
  let l := ChoiceLabel.occ n (s.choiceOcc.getD n 0)
  let i := oracleChoiceSource.chooseAt (.fin (hi - lo).toNat) l s1.choiceState
  refine ⟨(lo + i.val).toNat, s1, ?_, rfl, ?_, ?_⟩
  · have hi0 : 0 ≤ lo +
      (oracleChoiceSource.chooseAt (.fin (hi - lo).toNat)
       (ChoiceLabel.occ n (s.choiceOcc.getD n 0)) s.choiceState).val :=
    by omega
    simp only [Functor.map, EStateM.map, bind, EStateM.bind, occLabel, PreSail.occLabel,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, undefined_range_at,
          PreSail.undefined_range_at,
      ite_eq_left hle, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure,
          EStateM.pure,
      Sail.Int.toNatChecked, s1, l, i, bumpState, ite_eq_left hi0]
  · have hi_val : 0 ≤ lo + i.val := by omega
    omega
  · have hi_lt : i.val < (hi - lo).toNat + 1 := i.isLt
    omega

private theorem step_debug_draw (reg : RegisterRef Regs Int)
    (hgetset : ∀ v regs, reg.get (reg.set v regs) = v)
    (occ : Nat) (lo hi : Int)
    (hlo0 : 0 ≤ lo) (hle : lo ≤ hi) (s : State)
    (hok : reg.get s.regs = -1 ∨ (lo ≤ reg.get s.regs ∧ reg.get s.regs ≤ hi))
    (k : Unit → SailM Unit) :
    ∃ t : State,
      (if (reg.get s.regs == -1) = true then
        (occLabel occ >>= fun l => ((fun n => Sail.Int.toNatChecked n) <$> undefined_range_at l lo
                                    hi) >>=
          fun w => writeReg reg (w : Int) >>= k)
       else k ()) s = k () t ∧
      (t.regs = s.regs ∨ ∃ v : Int, lo ≤ v ∧ v ≤ hi ∧ t.regs = reg.set v s.regs) ∧
      (reg.get s.regs ≠ -1 → t.regs = s.regs) ∧
      lo ≤ reg.get t.regs ∧ reg.get t.regs ≤ hi := by
  by_cases hneg : reg.get s.regs = -1
  · obtain ⟨v, u, hv, hur, hvlo, hvhi⟩ := draw_range_toNatChecked occ lo hi hlo0 hle s
    let t : State := { u with regs := reg.set (v : Int) u.regs }
    have htr : t.regs = reg.set (v : Int) s.regs := by simp [t, hur]
    refine ⟨t, ?_, Or.inr ⟨v, hvlo, hvhi, htr⟩, fun hne => absurd hneg hne, ?_, ?_⟩
    · simp only [hneg, beq_self_eq_true, ite_true]
      have hbind : (occLabel occ >>= fun l => ((fun n => Sail.Int.toNatChecked n) <$>
                                               undefined_range_at l lo hi) >>=
          fun w => writeReg reg (w : Int) >>= k) =
          ((occLabel occ >>= fun l => (fun n => Sail.Int.toNatChecked n) <$> undefined_range_at l
            lo hi) >>=
          fun w => writeReg reg (w : Int) >>= k) := by simp only [bind_assoc]
      rw [hbind]
      simp only [bind, EStateM.bind] at hv ⊢
      rw [hv]
      simp only [writeReg, PreSail.writeReg_apply, t]
    · rw [htr, hgetset]; exact hvlo
    · rw [htr, hgetset]; exact hvhi
  · have hne : (reg.get s.regs == -1) = false := beq_false_of_ne hneg
    have hbd : lo ≤ reg.get s.regs ∧ reg.get s.regs ≤ hi := hok.resolve_left hneg
    refine ⟨s, ?_, Or.inl rfl, fun _ => rfl, hbd.1, hbd.2⟩
    simp only [hne, Bool.false_eq_true, ite_false]

theorem ksd_c27cEnsureDebugConfig : KeepsSysEl0Dbg (C27cEnsureDebugConfig ()) := by
  intro s h0 hn hd
  have hlim_ge2 : (2 : Int) ≤ debugCountLimit s.regs := by
    unfold debugCountLimit; split <;> decide
  have hlim_nat : ((debugCountLimit s.regs).toNat : Int) = debugCountLimit s.regs := by omega
  have hfac : C27cEnsureDebugConfig () = c27cLimit >>= (fun (limit : Nat) => (do
      let w__3 ← (( do readReg Register.NUM_BREAKPOINTS ) : SailM Int )
      if ((w__3 == (Neg.neg 1)) : Bool)
      then
        (do
          let w__4 ← (( do
            ((fun n => Sail.Int.toNatChecked n) <$>
             ((undefined_range_at (← occLabel 17) 2 limit))) )
            : SailM Nat )
          writeReg Register.NUM_BREAKPOINTS (w__4 : Nat))
      else (pure (()))
      let w__7 ← (( do
        if ((← do
             let w__5 ← (( do readReg Register.NUM_BREAKPOINTS ) : SailM Int )
             (pure (((w__5 ≥b 2) : Bool)))) : Bool)
        then
          (do
            let w__6 ← (( do readReg Register.NUM_BREAKPOINTS ) : SailM Int )
            (pure (((w__6 ≤b limit) : Bool))))
        else (pure false) ) : SailM Bool )
      ArmFull.assert w__7 "sail-inputs/29-armcert-c27c.sail:60.58-60.59"
      let w__8 ← (( do readReg Register.NUM_WATCHPOINTS ) : SailM Int )
      if ((w__8 == (Neg.neg 1)) : Bool)
      then
        (do
          let w__9 ← (( do
            ((fun n => Sail.Int.toNatChecked n) <$>
             ((undefined_range_at (← occLabel 18) 2 limit))) )
            : SailM Nat )
          writeReg Register.NUM_WATCHPOINTS (w__9 : Nat))
      else (pure (()))
      let w__12 ← (( do
        if ((← do
             let w__10 ← (( do readReg Register.NUM_WATCHPOINTS ) : SailM Int )
             (pure (((w__10 ≥b 2) : Bool)))) : Bool)
        then
          (do
            let w__11 ← (( do readReg Register.NUM_WATCHPOINTS ) : SailM Int )
            (pure (((w__11 ≤b limit) : Bool))))
        else (pure false) ) : SailM Bool )
      ArmFull.assert w__12 "sail-inputs/29-armcert-c27c.sail:64.58-64.59"
      let breakpoints ← (( do readReg Register.NUM_BREAKPOINTS ) : SailM Int )
      ArmFull.assert ((breakpoints ≥b 2) && (breakpoints ≤b limit))
          "sail-inputs/29-armcert-c27c.sail:66.50-66.51"
      let w__13 ← (( do readReg Register.__num_ctx_breakpoints ) : SailM Int )
      if ((w__13 == (Neg.neg 1)) : Bool)
      then
        (do
          let w__14 ← (( do
            ((fun n => Sail.Int.toNatChecked n) <$>
             ((undefined_range_at (← occLabel 19) 1 breakpoints)))
            ) : SailM Nat )
          writeReg Register.__num_ctx_breakpoints (w__14 : Nat))
      else (pure (()))
      let w__17 ← (( do
        if ((← do
             let w__15 ← (( do readReg Register.__num_ctx_breakpoints ) : SailM Int )
             (pure (((w__15 ≥b 1) : Bool)))) : Bool)
        then
          (do
            let w__16 ← (( do readReg Register.__num_ctx_breakpoints ) : SailM Int )
            (pure (((w__16 ≤b breakpoints) : Bool))))
        else (pure false) ) : SailM Bool )
      ArmFull.assert w__17 "sail-inputs/29-armcert-c27c.sail:70.76-70.77"
    : SailM Unit)) := by
    unfold C27cEnsureDebugConfig c27cLimit
    simp only [bind_assoc, pure_bind]
  rw [hfac, Regime.bind_okS (c27cLimit_debugCountLimit s).1]
  let lim : Nat := (debugCountLimit s.regs).toNat
  have hnb_ok : Register.NUM_BREAKPOINTS.get s.regs = -1 ∨
      (2 ≤ Register.NUM_BREAKPOINTS.get s.regs ∧ Register.NUM_BREAKPOINTS.get s.regs ≤ (lim : Int))
          :=
        by
    rcases hd.1 with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨h1, by omega⟩
  -- Step 1: readReg NUM_BREAKPOINTS + draw stage 1
  simp only [bind_assoc]
  rw [Regime.bind_okS (show (readReg Register.NUM_BREAKPOINTS : SailM Int) s = .ok
                       (Register.NUM_BREAKPOINTS.get s.regs) s from rfl)]
  obtain ⟨s1, hs1, hregs1, hnb1_keep, hnb1_lo,
          hnb1_hi⟩ := step_debug_draw Register.NUM_BREAKPOINTS (fun _ _ => rfl) 17 2 lim (by decide)
          (by omega) s hnb_ok _
  rw [hs1]
  have hp1 : s1.regs.PSTATE = s.regs.PSTATE := by rcases hregs1 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hlim1 : debugCountLimit s1.regs = debugCountLimit s.regs := by rcases hregs1 with h |
      ⟨_, _, _, h⟩ <;> simp [h]; rfl
  have hnw1 : Register.NUM_WATCHPOINTS.get s1.regs = Register.NUM_WATCHPOINTS.get s.regs := by
    rcases hregs1 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hnc1 : Register.__num_ctx_breakpoints.get s1.regs = Register.__num_ctx_breakpoints.get s.regs
      :=
    by
    rcases hregs1 with h | ⟨_, _, _, h⟩ <;> simp [h]
  -- Assert 1 passes:
  have hok_nb1 : (Register.NUM_BREAKPOINTS.get s1.regs ≥b 2) = true := by simp only
      [decide_eq_true_eq]; exact hnb1_lo
  have hok_nb2 : (Register.NUM_BREAKPOINTS.get s1.regs ≤b ((debugCountLimit s.regs).toNat : Int)) =
      true := by simp only [decide_eq_true_eq]; exact hnb1_hi
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, pure, EStateM.pure,
    hok_nb1, hok_nb2, ite_true, ArmFull.assert, PreSail.assert]
  -- Step 2: draw stage 2 (NUM_WATCHPOINTS)
  have hnw_ok : Register.NUM_WATCHPOINTS.get s1.regs = -1 ∨
      (2 ≤ Register.NUM_WATCHPOINTS.get s1.regs ∧ Register.NUM_WATCHPOINTS.get s1.regs ≤
       (lim : Int)) :=
        by
    rw [hnw1]; rcases hd.2.1 with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨h1, by omega⟩
  obtain ⟨s2, hs2, hregs2, _, hnw2_lo,
          hnw2_hi⟩ := step_debug_draw Register.NUM_WATCHPOINTS (fun _ _ => rfl) 18 2 lim (by decide)
          (by omega) s1 hnw_ok _
  simp only [bind, EStateM.bind] at hs2
  rw [hs2]
  have hp2 : s2.regs.PSTATE = s1.regs.PSTATE := by rcases hregs2 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hlim2 : debugCountLimit s2.regs = debugCountLimit s1.regs := by rcases hregs2 with h |
      ⟨_, _, _, h⟩ <;> simp [h]; rfl
  have hnb2 : Register.NUM_BREAKPOINTS.get s2.regs = Register.NUM_BREAKPOINTS.get s1.regs := by
    rcases hregs2 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hnc2 : Register.__num_ctx_breakpoints.get s2.regs = Register.__num_ctx_breakpoints.get
      s1.regs :=
    by
    rcases hregs2 with h | ⟨_, _, _, h⟩ <;> simp [h]
  -- Assert 2 & 3 pass:
  have hok_nw1 : (Register.NUM_WATCHPOINTS.get s2.regs ≥b 2) = true := by simp only
      [decide_eq_true_eq]; exact hnw2_lo
  have hok_nw2 : (Register.NUM_WATCHPOINTS.get s2.regs ≤b ((debugCountLimit s.regs).toNat : Int)) =
      true := by simp only [decide_eq_true_eq]; exact hnw2_hi
  have hok_nb2_1 : (Register.NUM_BREAKPOINTS.get s2.regs ≥b 2) = true := by rw [hnb2]; exact hok_nb1
  have hok_nb2_2 : (Register.NUM_BREAKPOINTS.get s2.regs ≤b ((debugCountLimit s.regs).toNat : Int))
      = true := by rw [hnb2]; exact hok_nb2
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, pure, EStateM.pure,
    hok_nw1, hok_nw2, hok_nb2_1, hok_nb2_2, Bool.and_self, ite_true, ArmFull.assert, PreSail.assert]
  -- Step 3: draw stage 3 (__num_ctx_breakpoints)
  have hnc_ok : Register.__num_ctx_breakpoints.get s2.regs = -1 ∨
      (1 ≤ Register.__num_ctx_breakpoints.get s2.regs ∧
       Register.__num_ctx_breakpoints.get s2.regs ≤ Register.NUM_BREAKPOINTS.get s2.regs) := by
    rw [hnc2, hnc1]
    rcases hd.2.2 with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      by_cases hnb0 : Register.NUM_BREAKPOINTS.get s.regs = -1
      · simp only [hnb0, ite_true] at h2; omega
      · simp only [hnb0, ite_false] at h2
        have heq : Register.NUM_BREAKPOINTS.get s1.regs = Register.NUM_BREAKPOINTS.get s.regs := by
          rw [hnb1_keep hnb0]
        omega
  obtain ⟨s3, hs3, hregs3, _, hnc3_lo,
          hnc3_hi⟩ := step_debug_draw Register.__num_ctx_breakpoints (fun _ _ => rfl) 19 1
          (Register.NUM_BREAKPOINTS.get s2.regs) (by decide) (by omega) s2 hnc_ok _
  simp only [bind, EStateM.bind] at hs3
  rw [hs3]
  have hp3 : s3.regs.PSTATE = s2.regs.PSTATE := by rcases hregs3 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hlim3 : debugCountLimit s3.regs = debugCountLimit s2.regs := by rcases hregs3 with h |
      ⟨_, _, _, h⟩ <;> simp [h]; rfl
  have hnb3 : Register.NUM_BREAKPOINTS.get s3.regs = Register.NUM_BREAKPOINTS.get s2.regs := by
    rcases hregs3 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hnw3 : Register.NUM_WATCHPOINTS.get s3.regs = Register.NUM_WATCHPOINTS.get s2.regs := by
    rcases hregs3 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hok_nc1 : (Register.__num_ctx_breakpoints.get s3.regs ≥b 1) = true := by simp only
      [decide_eq_true_eq]; exact hnc3_lo
  have hok_nc2 :
      (Register.__num_ctx_breakpoints.get s3.regs ≤b Register.NUM_BREAKPOINTS.get s2.regs) = true :=
          by simp only [decide_eq_true_eq]; exact hnc3_hi
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, pure, EStateM.pure,
    hok_nc1, hok_nc2, ite_true, ArmFull.assert, PreSail.assert]
  refine ⟨hp3.trans (hp2.trans hp1), ?_⟩
  unfold DebugResourcesWellFormed DebugCountOk
  refine ⟨Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, ?_⟩⟩
  have hnb3_ne : Register.NUM_BREAKPOINTS.get s3.regs ≠ -1 := by omega
  simp only [hnb3_ne, ite_false]
  omega

theorem numBreakpoints_eq : NumBreakpointsImplemented () = getNumBreakpoints () := by
  unfold NumBreakpointsImplemented __IMPDEF_integer ImpDefInt
  simp (config := {decide := true}) only [ite_false, ite_true]

theorem numWatchpoints_eq : NumWatchpointsImplemented () = getNumWatchpoints () := by
  unfold NumWatchpointsImplemented __IMPDEF_integer ImpDefInt
  simp (config := {decide := true}) only [ite_false, ite_true]

theorem ksd_numBreakpoints : KeepsSysEl0Dbg (NumBreakpointsImplemented ()) := by
  rw [numBreakpoints_eq]; unfold getNumBreakpoints
  exact ksd_bind ksd_c27cEnsureDebugConfig fun _ => ksd_of_kr (kr_readReg _)

theorem ksd_numWatchpoints : KeepsSysEl0Dbg (NumWatchpointsImplemented ()) := by
  rw [numWatchpoints_eq]; unfold getNumWatchpoints
  exact ksd_bind ksd_c27cEnsureDebugConfig fun _ => ksd_of_kr (kr_readReg _)

theorem ksd_effectiveMDSELR_EL1_BANK : KeepsSysEl0Dbg (EffectiveMDSELR_EL1_BANK ()) := by
  unfold EffectiveMDSELR_EL1_BANK
  refine ksd_bind ksd_numBreakpoints fun _ => ksd_bind ksd_numWatchpoints fun _ => ?_
  refine ksd_ite (fun _ => ksd_of_kr (kr_pure _)) fun _ => ?_
  refine ksd_of_kr ?_
  repeat' (first
    | kr_step_no_unfold
    | (ev_head ArmFull.undefined_range_at;
        exact kr_undef_range _ 0 _ (Int.ediv_nonneg (Int.natCast_nonneg _) (by decide))))

/-! ### O(n) join-point tactic `ks_step_no_unfold` for `KeepsSysEl0` -/

elab "ev_ks_read_pstate_bind" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.getAppFn.isConstOf ``KeepsSysEl0 do failure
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
  evalTactic (← `(tactic| refine kse_bind_readPstate (fun _ _ _ => ?_)))

elab "ks_prune_ite" : tactic => do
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
      | (apply kse_ite_true; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (apply kse_ite_false; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (apply ku_ite_true; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (apply ku_ite_false; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (refine kse_ite (fun _ => ?_) (fun _ => ?_))
      | (refine ku_ite (fun _ => ?_) (fun _ => ?_))))
  else
    evalTactic (← `(tactic| first
      | (refine kse_ite (fun _ => ?_) (fun _ => ?_))
      | (refine ku_ite (fun _ => ?_) (fun _ => ?_))))

macro "ksr_leaf" : tactic => `(tactic| first
  | (ev_head ArmFull.readReg; exact ksr_of_kr (kr_readReg _))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ksr_of_kr (kr_readReg _))
  | (ev_head Pure.pure; exact ksr_of_kr (kr_pure _))
  | (ev_head ArmFull.occLabel; exact ksr_of_kr (kr_occLabel _))
  | (ev_head ArmFull.undefined_bitvector_at; exact ksr_of_kr (kr_undef_bv _ _))
  | (ev_head ArmFull.undefined_int_at; exact ksr_of_kr (kr_undef_int _))
  | (ev_head ArmFull.undefined_bool_at; exact ksr_of_kr (kr_undef_bool _))
  | (ev_head ArmFull.Functions.IsFeatureImplemented; exact ksr_of_kr (kr_isFeatureImplemented _))
  | (ev_head ArmFull.Functions.HaveEL; exact ksr_of_kr (kr_haveEL _))
  | (ev_head ArmFull.Functions.HaveAArch32EL; exact ksr_of_kr (kr_haveAArch32EL _))
  | (ev_head ArmFull.Functions.EDSCR_read; exact ksr_of_kr kr_edscr_read)
  | (ev_head ArmFull.Functions.Halted; exact ksr_of_kr kr_halted)
  | (ev_head ArmFull.Functions.EL2Enabled; exact ksr_of_kr kr_el2Enabled)
  | (ev_head ArmFull.Functions.IsHighestEL; exact ksr_of_kr (kr_isHighestEL _))
  | (ev_head ArmFull.Functions.IsCurrentSecurityState; exact ksr_isCurrentSecurityState _)
  | (ev_head ArmFull.Functions.ICC_SRE_EL1_read; exact ksr_icc_sre_el1_read)
  | (ev_head ArmFull.Functions.MPAM3_EL3_read; exact ksr_of_kr kr_mpam3_el3_read)
  | (ev_head ArmFull.Functions.PhysicalCountInt; exact ksr_of_kr kr_physicalCountInt)
  | (ev_head ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field; exact ksr_of_kr kr_spmaccessr_el1)
  | (ev_head ArmFull.Functions.__get_selected_SPMACCESSR_EL2_field; exact ksr_of_kr kr_spmaccessr_el2)
  | (ev_head ArmFull.Functions.__get_selected_SPMACCESSR_EL3_field; exact ksr_of_kr kr_spmaccessr_el3)
  | (ev_head ArmFull.Functions.IsG1ActivityMonitorImplemented; exact ksr_of_kr (kr_isG1AM _ (by omega) (by omega)))
  | (ev_head ArmFull.Functions.IsG1ActivityMonitorOffsetImplemented; exact ksr_of_kr (kr_isG1AMOffset _ (by omega) (by omega)))
  | (ev_head ArmFull.Functions.X_read; exact ksr_of_kr (kr_x_read _ _ (by omega) (by omega) (by decide)))
  | (ev_head ArmFull.Functions.AArch64_ImpDefSysRegWrite; exact ksr_of_kr (kr_impdef_sysRegWrite _ _ _ _ _ _))
  | (ev_head ArmFull.Functions.AArch64_GetNumEventCountersAccessible; exact ksr_getNumEventCountersAccessible)
  | (ev_head ArmFull.Functions.__IMPDEF_boolean;
      first | exact ksr_of_kr kr_impdef_bool_am_fixed | exact ksr_of_kr kr_impdef_bool_el3_sdd
            | exact ksr_of_kr kr_impdef_bool_tdosa2 | exact ksr_of_kr kr_impdef_bool_tdosa3
            | exact ksr_of_kr kr_impdef_bool_fpscr | exact ksr_of_kr kr_impdef_bool_read))

elab "ev_ku_read_pstate_bind" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.getAppFn.isConstOf ``KeepsEl0User do failure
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
  evalTactic (← `(tactic| refine ku_bind_readPstate (fun _ _ _ => ?_)))

theorem ku_writeReg_pstate (p : ProcState) (h0 : p.EL = 0#2) (hn : p.nRW = 0#1) :
    KeepsEl0User (writeReg Register.PSTATE p) := by
  intro s _ _
  simp only [writeReg, PreSail.writeReg_apply, El0UserOK]
  exact ⟨h0, hn⟩

macro "ku_leaf" : tactic => `(tactic| first
  | (ev_head ArmFull.writeReg; first
      | exact ku_writeReg_nonPstate _ _ (fun _ => rfl)
      | exact ku_writeReg_pstate _ (by dsimp only; assumption) (by dsimp only; assumption))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; first
      | exact ku_writeReg_nonPstate _ _ (fun _ => rfl)
      | exact ku_writeReg_pstate _ (by dsimp only; assumption) (by dsimp only; assumption))
  | (ev_head ArmFull.Functions.AMEVCNTR0_EL0_set; exact ku_amevcntr0_set _ _)
  | (ev_head ArmFull.Functions.__set_CNTHPS_CTL_EL2; exact ku_set_CNTHPS_CTL_EL2 _)
  | (ev_head ArmFull.Functions.__set_CNTHP_CTL_EL2; exact ku_set_CNTHP_CTL_EL2 _)
  | (ev_head ArmFull.Functions.__set_CNTHVS_CTL_EL2; exact ku_set_CNTHVS_CTL_EL2 _)
  | (ev_head ArmFull.Functions.__set_CNTHV_CTL_EL2; exact ku_set_CNTHV_CTL_EL2 _)
  | (ev_head ArmFull.Functions.__set_CNTP_CTL_EL0; exact ku_set_CNTP_CTL_EL0 _)
  | (ev_head ArmFull.Functions.__set_CNTV_CTL_EL0; exact ku_set_CNTV_CTL_EL0 _)
  | (ev_head ArmFull.Functions.__set_FPCR; exact ku_set_FPCR _)
  | (ev_head ArmFull.Functions.__set_PMCR_EL0; exact ku_set_PMCR_EL0 _)
  | (ev_head ArmFull.Functions.DBGDTR_EL0_write; exact ku_dbgdtr_el0_write _)
  | (ev_head ArmFull.Functions.SetPSTATE_SVCR; exact ku_setPSTATE_SVCR _))

macro "ksr_step_no_unfold" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine ksr_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine ksr_ite (fun _ => ?_) (fun _ => ?_))
  | ksr_leaf)

macro "ksd_step_no_unfold" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine ksd_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine ksd_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head ArmFull.Functions.EffectiveMDSELR_EL1_BANK; exact ksd_effectiveMDSELR_EL1_BANK)
  | (apply ksd_of_kr; kr_step_no_unfold))

macro "ks_step_no_unfold" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_ks_read_pstate_bind
  | ev_ku_read_pstate_bind
  | (ev_head Bind.bind; first
      | (refine kse_bind_read ?_ (fun _ => ?_); ksr_leaf)
      | (refine kse_bind_user ?_ (fun _ => ?_); ku_leaf)
      | (refine kse_bind_read ?_ (fun _ => ?_); focus ((repeat' ksr_step_no_unfold); done))
      | (refine kse_bind_dbg ?_ (fun _ => ?_); focus ((repeat' ksd_step_no_unfold); done))
      | (refine ku_bind ?_ (fun _ => ?_); ku_leaf))
  | (ev_head ite; ks_prune_ite)
  | (ev_head dite; refine kse_dite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; first | exact kse_pure _ | exact ku_pure _)
  | (ev_head ArmFull.sailThrow; first | exact kse_throwUndef | exact ku_throwUndef)
  | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
      exact kse_trap _ _ (by decide) (by decide))
  | (apply kse_of_ksr; ksr_leaf)
  | (apply kse_of_ku; ku_leaf)
  | ku_leaf
  | ku_step_no_unfold)

/-! ### Segment chaining (`KeepsSysEl0Seg`) for `AArch64_AutoGen_SysRegWrite__seg0..6` -/

/-- Segment invariant: `true` means no handler matched (registers unchanged, `SysEl0Ctx` preserved
for the next segment); `false` means a handler matched and satisfied `El0UserOK`. -/
def KeepsSysEl0Seg (m : SailM Bool) : Prop :=
  ∀ s, SysEl0Ctx s.regs →
    match m s with
    | .ok true t => t.regs = s.regs
    | .ok false t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

theorem kseg_pure_true : KeepsSysEl0Seg (pure true) :=
  fun _ _ => rfl

theorem kseg_ite {c : Prop} [Decidable c] {a b : SailM Bool}
    (ha : c → KeepsSysEl0Seg a) (hb : ¬ c → KeepsSysEl0Seg b) :
    KeepsSysEl0Seg (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem kseg_handler {m : SailM Unit} (hm : KeepsSysEl0 m) :
    KeepsSysEl0Seg (do m; pure false) := by
  intro s ctx
  have h := hm s ctx
  cases o : m s with
  | ok a t =>
    rw [o] at h
    simp only [bind, EStateM.bind, o, pure, EStateM.pure]
    exact h
  | error e t =>
    rw [o] at h
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h

theorem kse_chain_seg {seg : SailM Bool} {rest : SailM Unit}
    (hseg : KeepsSysEl0Seg seg) (hrest : KeepsSysEl0 rest) :
    KeepsSysEl0 (do let b ← seg; if b then rest else pure ()) := by
  intro s ctx
  have h1 := hseg s ctx
  cases o : seg s with
  | ok b t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases b with
    | true =>
      simp only [ite_true]
      exact hrest t (h1.symm ▸ ctx)
    | false =>
      simp only [Bool.false_eq_true, ite_false, pure, EStateM.pure, El0UserOK]
      exact h1
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

end IsaWitness.Std.UserView.Decode
end
