/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeSeg01
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeSeg23
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeSeg45
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeSeg67
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeSeg89
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeSelectors
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeFamilies
public import IsaWitness.Std.Forms.System.Registers
public import IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Std.UserView.Cycle.Internal.CycleSError
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg67
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeWrapper
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeSelectors
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeFamilies
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Kit.Debug.Internal.SysTablePmu

public section

/-! Full-selector EL0 MRS (`AArch64_AutoGen_SysRegRead`, `AArch64_SysRegRead`, `Mrs.execute`)
`El0UserOK` / `NoME` / `NoSee` / `AvoidsSErrorAt` wrapper. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Forms.System

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### 1. Full-selector `AArch64_AutoGen_SysRegRead` -/

theorem kse_autoGen_sysRegRead (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (hop0 : op0 = 2#2 ∨ op0 = 3#2) (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AArch64_AutoGen_SysRegRead el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead
  exact kse_chain_seg (kseg_sysRegRead_seg0 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegRead_seg1 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegRead_seg2 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegRead_seg3 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegRead_seg4 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegRead_seg5 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegRead_seg6 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegRead_seg7 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegRead_seg8 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_sysRegRead_seg9 el op0 op1 CRn op2 CRm t ht0 ht31 hop0

/-! ### 2. `X_read` exact value and post-dispatch helpers -/

private theorem bv64_extract_cast (v : BitVec 64) :
    Sail.BitVec.castWidth (m := 64) (Sail.BitVec.extractLsb v 63 0) = v := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']

private theorem get_R_eq (n : Nat) (hn : n < 31) (s : State) :
    get_R n s = .ok (getGprRegs n s.regs) s := by
  unfold get_R getGprRegs
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | rfl | omega

private theorem x_read_64_eq (t : BitVec 5) (s : State) :
    X_read (t.toNat : Int) 64 s = .ok (getGprRegs t.toNat s.regs) s := by
  have hlt : t.toNat < 32 := t.isLt
  unfold X_read
  have ha1 : (((t.toNat : Int) ≥b 0) && ((t.toNat : Int) ≤b 31)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have ha2 : (((64 == 8) || ((64 == 16) || ((64 == 32) || (64 == 64)))) : Bool) = true := rfl
  simp only [ha1, ha2, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  by_cases h31 : t.toNat = 31
  · simp only [h31, bne_self_eq_false, Bool.false_eq_true, ite_false, getGprRegs]
    rfl
  · have hne : ((t.toNat : Int) != 31) = true := by simp only [bne_iff_ne, ne_eq]; omega
    simp only [hne, ite_true, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]
    have hget := get_R_eq t.toNat (by omega) s
    simp only [bind, EStateM.bind, hget, pure, EStateM.pure]
    congr 1
    exact bv64_extract_cast _

private theorem kr_checkNVCondsIfCurrentEL (op0 op1 crn crm op2 : Int) :
    KeepsEl0Read (AArch64_CheckNVCondsIfCurrentEL op0 op1 crn crm op2) := by
  unfold AArch64_CheckNVCondsIfCurrentEL
  repeat' (first
    | kr_step_no_unfold
    | (ev_head ArmFull.Functions.HaveNVExt; exact by unfold HaveNVExt; exact kr_isFeatureImplemented _))

private theorem kr_elem_read_128 (w : BitVec 128) (e : Int) (he0 : 0 ≤ e) (he3 : e ≤ 3) :
    KeepsEl0Read (Elem_read w e 32) := by
  unfold Elem_read
  have ha : ((e ≥b 0) && (((e +i 1) *i (32 : Nat)) ≤b (Sail.BitVec.length w))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Sail.BitVec.length]
    change 0 ≤ e ∧ (e + 1) * (32 : Int) ≤ 128
    omega
  simp only [ha, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  exact kr_pure _

private theorem kr_rol_256 (v : BitVec 256) : KeepsEl0Read (ROL v 32) := by
  unfold ROL
  have ha : (((32 : Int) ≥b 0) && ((32 : Int) ≤b (Sail.BitVec.length v))) = true := by
    rw [show Sail.BitVec.length v = 256 from rfl]; decide
  simp only [ha, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  exact kr_pure _

private theorem kr_forIn_03 {β : Type} (init : β) (f : Int → β → SailM (ForInStep β))
    (hf : ∀ i b, 0 ≤ i → i ≤ 3 → KeepsEl0Read (f i b)) :
    KeepsEl0Read (ForIn.forIn ([(0 : Nat):(3 : Nat):1]i) init f) := by
  intro s h0 hn
  have hrun := ku_forIn_intRange_pres (P := fun r => r = s.regs) ([(0 : Nat):(3 : Nat):1]i) init f
    (fun i hi b u hu0 hun hus => by
      have hbd : 0 ≤ i ∧ i ≤ 3 := by simpa using hi.1
      have hi0 : 0 ≤ i := hbd.1
      have hi3 : i ≤ 3 := hbd.2
      have hr := hf i b hi0 hi3 u hu0 hun
      cases o : f i b u with
      | ok res w => rw [o] at hr; exact ⟨(hr.trans hus).symm ▸ h0, (hr.trans hus).symm ▸ hn, hr.trans hus⟩
      | error e w => rw [o] at hr; cases e <;> exact hr)
    s h0 hn rfl
  cases o : ForIn.forIn ([(0 : Nat):(3 : Nat):1]i) init f s with
  | ok a w => rw [o] at hrun; exact hrun.2.2
  | error e w => rw [o] at hrun; cases e <;> exact hrun

private theorem kr_sha256hash (x y w : BitVec 128) (part1 : Bool) :
    KeepsEl0Read (SHA256hash x y w part1) := by
  unfold SHA256hash
  repeat' (first
    | kr_step_no_unfold
    | (ev_head ForIn.forIn; refine kr_forIn_03 _ _ (fun i b hi0 hi3 => ?_))
    | (ev_head ArmFull.Functions.Elem_read; exact kr_elem_read_128 w _ (by omega) (by omega))
    | (ev_head ArmFull.Functions.ROL; exact kr_rol_256 _)
    | split)

private theorem ku_bind_kr_helper {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0Read m) (hk : ∀ a, KeepsEl0User (k a)) : KeepsEl0User (m >>= k) :=
  ku_bind (kr_to_ku hm) hk

private theorem ku_genRandomNum (isRNDRRS : Bool) :
    KeepsEl0User (genRandomNum isRNDRRS) := by
  unfold genRandomNum
  refine ku_bind_readPstate fun p0 h0 hn => ku_bind (ku_writeReg_pstate _ h0 hn) fun _ => ?_
  refine ku_bind_readPstate fun p1 h1 hn1 => ku_bind (ku_writeReg_pstate _ h1 hn1) fun _ => ?_
  refine ku_bind_readPstate fun p2 h2 hn2 => ku_bind (ku_writeReg_pstate _ h2 hn2) fun _ => ?_
  refine ku_bind_readPstate fun p3 h3 hn3 => ku_bind (ku_writeReg_pstate _ h3 hn3) fun _ => ?_
  refine ku_bind_kr_helper (kr_readReg _) fun _ => ?_
  refine ku_bind_kr_helper (kr_readReg _) fun _ => ?_
  refine ku_bind_kr_helper (kr_readReg _) fun _ => ?_
  refine ku_bind_kr_helper (kr_sha256hash _ _ _ _) fun _ => ku_pure _

private theorem kr_haveAArch64 : KeepsEl0Read (HaveAArch64 ()) := by
  unfold HaveAArch64; repeat' kr_step_no_unfold

private theorem kr_havePMUv3ICNTR : KeepsEl0Read (HavePMUv3ICNTR ()) := by
  unfold HavePMUv3ICNTR; repeat' kr_step_no_unfold

private theorem pmuCounterMask_gpr_run (t : BitVec 5) (r0 : Regs) (ctx : SysEl0Ctx r0)
    (hno32 : noAArch32Above r0) (haa64 : featureAt r0 .FEAT_AA64EL0 = true)
    (u : State) (hu : OnlyGprAt t r0 u.regs) :
    ∃ mask w, PMUCounterMask () u = .ok mask w ∧ w.regs = u.regs := by
  have hp := onlyGpr_pstate t r0 u.regs hu
  have hpmu := (onlyGpr_pmu t r0 u.regs hu).2 ctx.pmu
  have hwide : noAArch32Above u.regs := by
    rcases hu with eq | ⟨v, eq⟩
    · rw [eq]; exact hno32
    · rw [eq]; unfold setGprRegs; split <;> exact hno32
  have haa : featureAt u.regs .FEAT_AA64EL0 = true := by
    rcases hu with eq | ⟨v, eq⟩
    · rw [eq]; exact haa64
    · rw [eq]; unfold setGprRegs; split <;> exact haa64
  obtain ⟨mask, hrun⟩ := SysTable.pmuMask_run u (hp.symm ▸ ctx.el0) (hp.symm ▸ ctx.a64) hwide haa hpmu
  exact ⟨mask, _, hrun, skipState_regs _ _⟩

/-! ### 3. `KeepsOnlyGprME` combinators for PMU/PMEV post-dispatch tail -/

private def KeepsOnlyGprME (t : BitVec 5) (r0 : Regs) {α : Type} (m : SailME Unit α) : Prop :=
  ∀ u, OnlyGprAt t r0 u.regs →
    match m u with
    | .ok (.ok _) w => OnlyGprAt t r0 w.regs
    | .ok (.error (.inr _)) w => OnlyGprAt t r0 w.regs
    | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

private theorem kogme_pure (t : BitVec 5) (r0 : Regs) {α : Type} (a : α) :
    KeepsOnlyGprME t r0 (pure a : SailME Unit α) := fun _ h => h

private theorem kogme_throwUndef (t : BitVec 5) (r0 : Regs) {α : Type} :
    KeepsOnlyGprME t r0 (sailThrow (.Error_Undefined ()) : SailME Unit α) := fun _ _ => Or.inl rfl

private theorem kogme_bind (t : BitVec 5) (r0 : Regs) {α β : Type}
    {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsOnlyGprME t r0 m) (hk : ∀ a, KeepsOnlyGprME t r0 (k a)) :
    KeepsOnlyGprME t r0 (m >>= k) := by
  intro u hu; have h1 := hm u hu
  cases o : m u with
  | ok r w =>
    rw [o] at h1
    cases r with
    | ok a => simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]; exact hk a w h1
    | error e => simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]; cases e with | inl e => cases e <;> exact h1 | inr _ => exact h1
  | error e w => simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]; rw [o] at h1; cases e <;> exact h1

private theorem kogme_ite (t : BitVec 5) (r0 : Regs) {α : Type} {c : Prop} [Decidable c]
    {a b : SailME Unit α} (ha : c → KeepsOnlyGprME t r0 a) (hb : ¬ c → KeepsOnlyGprME t r0 b) :
    KeepsOnlyGprME t r0 (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem kogme_ite_false (t : BitVec 5) (r0 : Regs) {α : Type} {c : Prop} [Decidable c]
    {a b : SailME Unit α} (hc : ¬ c) (hb : KeepsOnlyGprME t r0 b) :
    KeepsOnlyGprME t r0 (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

private theorem kogme_of_kr (t : BitVec 5) (r0 : Regs) (ctx : SysEl0Ctx r0)
    {α : Type} {m : SailM α} (hm : KeepsEl0Read m) :
    KeepsOnlyGprME t r0 (liftM m : SailME Unit α) := by
  intro u hu
  have hp := onlyGpr_pstate t r0 u.regs hu
  have h1 := hm u (hp.symm ▸ ctx.el0) (hp.symm ▸ ctx.a64)
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map]
  cases o : m u with
  | ok a w => rw [o] at h1; simp only [o]; rw [h1]; exact hu
  | error e w => rw [o] at h1; simp only [o]; cases e <;> exact h1

private theorem kogme_x_set (t : BitVec 5) (r0 : Regs) (v : BitVec 64) :
    KeepsOnlyGprME t r0 (liftM (X_set (t.toNat : Int) 64 v) : SailME Unit Unit) := by
  intro u hu
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    x_set_64_eq t v u]
  exact onlyGpr_setGpr t r0 u.regs v hu

private theorem kogme_restore_trap (t : BitVec 5) (r0 : Regs) (ctx : SysEl0Ctx r0) :
    KeepsOnlyGprME t r0 (do
      liftM (X_set (t.toNat : Int) 64 (getGprRegs t.toNat r0))
      liftM (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8))) := by
  intro u hu
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind, x_set_64_eq t _ u]
  let u' : State := { u with regs := setGprRegs t.toNat (getGprRegs t.toNat r0) u.regs }
  have hu' : u'.regs = r0 := onlyGpr_restore t r0 u.regs hu
  have htrap := ksno_trap EL2 (BitVec.toNat 0x18#8) (by decide) (by decide) u' (hu'.symm ▸ ctx)
  cases o : AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) u' with
  | ok a w => rw [o] at htrap; exact False.elim htrap
  | error e w => rw [o] at htrap; cases e <;> exact htrap

private theorem kogme_restore_trap_bind (t : BitVec 5) (r0 : Regs) (ctx : SysEl0Ctx r0)
    {β : Type} (k : Unit → SailME Unit β) :
    KeepsOnlyGprME t r0 (liftM (X_set (t.toNat : Int) 64 (getGprRegs t.toNat r0)) >>= fun _ =>
      liftM (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)) >>= k) := by
  intro u hu
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind, x_set_64_eq t _ u]
  let u' : State := { u with regs := setGprRegs t.toNat (getGprRegs t.toNat r0) u.regs }
  have hu' : u'.regs = r0 := onlyGpr_restore t r0 u.regs hu
  have htrap := ksno_trap EL2 (BitVec.toNat 0x18#8) (by decide) (by decide) u' (hu'.symm ▸ ctx)
  cases o : AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) u' with
  | ok a w => rw [o] at htrap; exact False.elim htrap
  | error e w => rw [o] at htrap; cases e <;> exact htrap

private theorem kogme_pmuCounterMask (t : BitVec 5) (r0 : Regs) (ctx : SysEl0Ctx r0)
    (hno32 : noAArch32Above r0) (haa64 : featureAt r0 .FEAT_AA64EL0 = true) :
    KeepsOnlyGprME t r0 (liftM (PMUCounterMask ()) : SailME Unit (BitVec 64)) := by
  intro u hu
  obtain ⟨mask, w, hrun, hregs⟩ := pmuCounterMask_gpr_run t r0 ctx hno32 haa64 u hu
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    hrun]
  rw [hregs]; exact hu

private theorem kogme_getNumEventCounters (t : BitVec 5) (r0 : Regs) (ctx : SysEl0Ctx r0) :
    KeepsOnlyGprME t r0 (liftM (GetNumEventCounters ()) : SailME Unit Int) := by
  intro u hu
  have hp := onlyGpr_pstate t r0 u.regs hu
  have h1 : match GetNumEventCounters () u with
      | .ok _ w => w.regs = u.regs
      | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .error _ _ => False := by
    rw [getNumEventCounters_eq]
    exact kr_readReg Register.NUM_PMU_COUNTERS u (hp.symm ▸ ctx.el0) (hp.symm ▸ ctx.a64)
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map]
  cases o : GetNumEventCounters () u with
  | ok a w => rw [o] at h1; simp only [o]; rw [h1]; exact hu
  | error e w => rw [o] at h1; simp only [o]; cases e <;> exact h1

private theorem kogme_getNumEventCountersAccessible (t : BitVec 5) (r0 : Regs) (ctx : SysEl0Ctx r0) :
    KeepsOnlyGprME t r0 (liftM (AArch64_GetNumEventCountersAccessible ()) : SailME Unit Int) := by
  intro u hu
  have hp := onlyGpr_pstate t r0 u.regs hu
  have hpmu := (onlyGpr_pmu t r0 u.regs hu).2 ctx.pmu
  have h1 := accessible_counters_bounds u (hp.symm ▸ ctx.el0) (hp.symm ▸ ctx.a64) hpmu
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map]
  cases o : AArch64_GetNumEventCountersAccessible () u with
  | ok a w => rw [o] at h1; simp only [o]; rw [h1.1]; exact hu
  | error e w => rw [o] at h1; simp only [o]; cases e <;> exact h1

private theorem kogme_bind_readPmselr (t : BitVec 5) (r0 : Regs) {α : Type}
    {k : BitVec 64 → SailME Unit α}
    (hk : ∀ v, v = Register.PMSELR_EL0.get r0 → KeepsOnlyGprME t r0 (k v)) :
    KeepsOnlyGprME t r0 (liftM (readReg Register.PMSELR_EL0) >>= k) := by
  intro u hu
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind,
    readReg, PreSail.readReg_apply]
  exact hk (Register.PMSELR_EL0.get u.regs) (onlyGpr_pmselr t r0 u.regs hu) u hu

private theorem kogme_assert (t : BitVec 5) (r0 : Regs) (b : Bool) (msg : String) (hb : b = true) :
    KeepsOnlyGprME t r0 (liftM (ArmFull.assert b msg) : SailME Unit Unit) := by
  subst hb; intro u hu; exact hu

/-! ### 4. Pre-dispatch prefix & full `AArch64_SysRegRead` wrapper -/

private def El0UserOKME {α : Type}
    (r : EStateM.Result (Sail.Error exception) State (Except (Sail.Error exception ⊕ Unit) α)) : Prop :=
  match r with
  | .ok (.ok _) u => u.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.nRW = 0#1
  | .ok (.error (.inr _)) u => u.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.nRW = 0#1
  | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
  | .ok (.error (.inl _)) _ => False
  | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
  | .error _ _ => False

private def KeepsSysReadAt (r0 : Regs) {α : Type} (m : SailME Unit α) : Prop :=
  ∀ u, u.regs = r0 → El0UserOKME (m u)

private theorem ksra_sailME_run {m : SailME Unit Unit} (s : State) (h : KeepsSysReadAt s.regs m) :
    El0UserOK (SailME.run m s) := by
  have hm := h s rfl
  simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run]
  cases o : m s with
  | ok r u =>
    rw [o] at hm
    simp only [bind, EStateM.bind, o]
    cases r with
    | ok _ => simp only [pure, EStateM.pure]; exact hm
    | error e =>
      cases e with
      | inl e => simp only [throw, MonadExceptOf.throw, EStateM.throw]; cases e <;> exact hm
      | inr _ => simp only [pure, EStateM.pure]; exact hm
  | error e u =>
    rw [o] at hm
    simp only [bind, EStateM.bind, o]
    cases e <;> exact hm

private theorem ksra_bind_read {r0 : Regs} (ctx : SysEl0Ctx r0) {α β : Type}
    {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsSysEl0MERead m) (hk : ∀ a, KeepsSysReadAt r0 (k a)) :
    KeepsSysReadAt r0 (m >>= k) := by
  intro u hu
  have h1 := hm u (hu.symm ▸ ctx)
  cases o : m u with
  | ok r w =>
    rw [o] at h1
    cases r with
    | ok a =>
      simp only [El0UserOKME, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]
      exact hk a w (h1.trans hu)
    | error e =>
      simp only [El0UserOKME, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]
      cases e with
      | inl e => cases e <;> exact h1
      | inr _ => exact ⟨(h1.trans hu).symm ▸ ctx.el0, (h1.trans hu).symm ▸ ctx.a64⟩
  | error e w =>
    rw [o] at h1
    simp only [El0UserOKME, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]
    cases e <;> exact h1

private theorem ksra_throwUndef {r0 : Regs} {α : Type} :
    KeepsSysReadAt r0 (sailThrow (.Error_Undefined ()) : SailME Unit α) :=
  fun _ _ => Or.inl rfl

private theorem ksra_trap {r0 : Regs} (ctx : SysEl0Ctx r0) (el : BitVec 2) (ec : Int)
    (hel : el = EL1 ∨ el = EL2 ∨ el = EL3)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) :
    KeepsSysReadAt r0 (liftM (AArch64_SystemAccessTrap el ec) : SailME Unit Unit) := by
  intro u hu
  have h := ksno_trap el ec hel hec u (hu.symm ▸ ctx)
  simp only [El0UserOKME, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
    Functor.map, EStateM.map]
  cases o : AArch64_SystemAccessTrap el ec u with
  | ok _ _ => rw [o] at h; exact False.elim h
  | error e _ => rw [o] at h; simp only [o]; cases e <;> exact h

private theorem ksra_join_read {r0 : Regs} (ctx : SysEl0Ctx r0) {β : Type} {c : Prop} [Decidable c]
    {a : SailME Unit Unit} {k : Unit → SailME Unit β}
    (hm : KeepsSysEl0MERead a) (hk : KeepsSysReadAt r0 (k ())) :
    KeepsSysReadAt r0 (if c then a >>= k else k ()) := by
  by_cases h : c
  · rw [ite_eq_left h]
    exact ksra_bind_read ctx hm (fun x => by cases x; exact hk)
  · rw [ite_eq_right h]
    exact hk

private theorem ksr_accessibleCounters : KeepsSysEl0Read (AArch64_GetNumEventCountersAccessible ()) := by
  intro s ctx
  have h := accessible_counters_bounds s ctx.el0 ctx.a64 ctx.pmu
  cases o : AArch64_GetNumEventCountersAccessible () s with
  | ok _ u => rw [o] at h; exact h.1
  | error e _ => rw [o] at h; cases e <;> exact h

private theorem ksra_ite {r0 : Regs} {α : Type} {c : Prop} [Decidable c]
    {a b : SailME Unit α} (ha : c → KeepsSysReadAt r0 a) (hb : ¬ c → KeepsSysReadAt r0 b) :
    KeepsSysReadAt r0 (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem ksra_bind_x_read (t : BitVec 5) {r0 : Regs} {β : Type} {k : BitVec 64 → SailME Unit β}
    (hk : KeepsSysReadAt r0 (k (getGprRegs t.toNat r0))) :
    KeepsSysReadAt r0 (liftM (X_read (t.toNat : Int) 64) >>= k) := by
  intro u hu
  simp only [El0UserOKME, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind, x_read_64_eq t u, hu]
  exact hk u hu

private theorem ksra_bind_readPstate {r0 : Regs} {β : Type} {k : ProcState → SailME Unit β}
    (hk : KeepsSysReadAt r0 (k r0.PSTATE)) :
    KeepsSysReadAt r0 (liftM (readReg Register.PSTATE) >>= k) := by
  intro u hu
  simp only [El0UserOKME, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind, readReg,
    PreSail.readReg_apply, hu]
  exact hk u hu

private theorem ksra_bind_noOk {r0 : Regs} (ctx : SysEl0Ctx r0) {α β : Type}
    {m : SailM α} {k : α → SailME Unit β} (hm : KeepsSysEl0NoOk m) :
    KeepsSysReadAt r0 (liftM m >>= k) := by
  intro u hu
  have h1 := hm u (hu.symm ▸ ctx)
  simp only [El0UserOKME, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind]
  cases o : m u with
  | ok _ _ => rw [o] at h1; exact False.elim h1
  | error e _ => rw [o] at h1; simp only [o]; cases e <;> exact h1

private theorem ksra_bind_onlyGpr (t : BitVec 5) {r0 : Regs} (ctx : SysEl0Ctx r0) {α β : Type}
    {m : SailM α} {k : α → SailME Unit β}
    (hm : KeepsSysEl0OnlyGpr t m) (hk : ∀ a, KeepsOnlyGprME t r0 (k a)) :
    KeepsSysReadAt r0 (liftM m >>= k) := by
  intro u hu
  have h1 := hm u (hu.symm ▸ ctx)
  simp only [El0UserOKME, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind]
  cases o : m u with
  | ok a w =>
    rw [o] at h1; simp only [o]
    have h2 := hk a w (hu ▸ h1)
    cases o2 : k a w with
    | ok r v =>
      rw [o2] at h2
      cases r with
      | ok _ => have hp := onlyGpr_pstate t r0 v.regs h2; exact ⟨hp.symm ▸ ctx.el0, hp.symm ▸ ctx.a64⟩
      | error e =>
        cases e with
        | inl e => cases e <;> exact h2
        | inr _ => have hp := onlyGpr_pstate t r0 v.regs h2; exact ⟨hp.symm ▸ ctx.el0, hp.symm ▸ ctx.a64⟩
    | error e v => rw [o2] at h2; cases e <;> exact h2
  | error e w => rw [o] at h1; simp only [o]; cases e <;> exact h1

private theorem ksra_bind_pmxevcntr (t : BitVec 5) {r0 : Regs} (ctx : SysEl0Ctx r0)
    (hfgt : featureAt r0 .FEAT_FGT = true) {β : Type} {k : Unit → SailME Unit β}
    (hk : BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get r0)) < 31 →
      KeepsOnlyGprME t r0 (k ())) :
    KeepsSysReadAt r0
      (liftM (AArch64_AutoGen_SysRegRead r0.PSTATE.EL 3#2 3#3 9#4 2#3 13#4 t.toNat) >>= k) := by
  intro u hu
  have hauto := autoGen_read_pmxevcntr_el0_sel r0.PSTATE.EL t u (hu.symm ▸ ctx) (hu.symm ▸ hfgt)
  simp only [El0UserOKME, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind]
  cases o : AArch64_AutoGen_SysRegRead r0.PSTATE.EL 3#2 3#3 9#4 2#3 13#4 t.toNat u with
  | error e w => rw [o] at hauto; simp only [o]; cases e <;> exact hauto
  | ok a w =>
    rw [o] at hauto; simp only [o]
    cases a
    rcases hauto with ⟨hog, hsel_lt⟩
    have hsel_r0 : BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get r0)) < 31 := by
      rw [← onlyGpr_pmselr t r0 w.regs (hu ▸ hog)]; exact hsel_lt
    have h2 := hk hsel_r0 w (hu ▸ hog)
    cases o2 : k () w with
    | error e v => rw [o2] at h2; cases e <;> exact h2
    | ok r v =>
      rw [o2] at h2
      cases r with
      | ok _ => have hp := onlyGpr_pstate t r0 v.regs h2; exact ⟨hp.symm ▸ ctx.el0, hp.symm ▸ ctx.a64⟩
      | error e =>
        cases e with
        | inl e => cases e <;> exact h2
        | inr _ => have hp := onlyGpr_pstate t r0 v.regs h2; exact ⟨hp.symm ▸ ctx.el0, hp.symm ▸ ctx.a64⟩

private theorem ksra_bind_kse_kume {r0 : Regs} (ctx : SysEl0Ctx r0) {α β : Type}
    {m : SailM α} {k : α → SailME Unit β}
    (hm : KeepsSysEl0 m) (hk : ∀ a, KeepsEl0UserME (k a)) :
    KeepsSysReadAt r0 (liftM m >>= k) := by
  intro u hu
  have h1 := hm u (hu.symm ▸ ctx)
  simp only [El0UserOKME, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind]
  cases o : m u with
  | ok a w => rw [o] at h1; simp only [o]; exact hk a w h1.1 h1.2
  | error e w => rw [o] at h1; simp only [o]; cases e <;> exact h1

private theorem kume_ite_false {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (hc : ¬ c) (hb : KeepsEl0UserME b) : KeepsEl0UserME (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

private theorem kume_join {β : Type} {c : Prop} [Decidable c]
    {a : SailME Unit Unit} {k : Unit → SailME Unit β}
    (ha : c → KeepsEl0UserME a) (hk : KeepsEl0UserME (k ())) :
    KeepsEl0UserME (if c then a >>= k else k ()) := by
  by_cases h : c
  · rw [ite_eq_left h]
    exact kume_bind (ha h) (fun x => by cases x; exact hk)
  · rw [ite_eq_right h]
    exact hk

private theorem pmev_cond_false (op0 op1 crn crm op2 : Int)
    (hcrm : 0 ≤ crm ∧ crm < 16) (hop2 : 0 ≤ op2 ∧ op2 < 8)
    (h_pmev : ¬(op0 = 3 ∧ op1 = 3 ∧ crn = 14 ∧ 8 ≤ crm ∧ ¬(crm = 15 ∧ op2 = 7))) :
    ¬((op0 == 3 && crn == 14 && op1 == 3 &&
        (BitVec.castWidth (integer_subrange crm 3 2) == 2#2 ||
          BitVec.castWidth (integer_subrange crm 3 2) == 3#2 &&
            BitVec.castWidth (integer_subrange crm 1 0 +++ integer_subrange op2 2 0) != 31#5)) = true) := by
  intro h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hbits⟩
  have hcrm_c : crm = 0 ∨ crm = 1 ∨ crm = 2 ∨ crm = 3 ∨ crm = 4 ∨ crm = 5 ∨ crm = 6 ∨ crm = 7 ∨
                crm = 8 ∨ crm = 9 ∨ crm = 10 ∨ crm = 11 ∨ crm = 12 ∨ crm = 13 ∨ crm = 14 ∨ crm = 15 := by omega
  have hop2_c : op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 3 ∨ op2 = 4 ∨ op2 = 5 ∨ op2 = 6 ∨ op2 = 7 := by omega
  rcases hcrm_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (revert hbits; decide)
    | (apply h_pmev; refine ⟨rfl, rfl, rfl, by decide, by omega⟩)
    | (rcases hop2_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       all_goals first | (revert hbits; decide) | (apply h_pmev; refine ⟨rfl, rfl, rfl, by decide, by omega⟩))

private theorem kume_of_kr {α : Type} {m : SailM α} (hm : KeepsEl0Read m) :
    KeepsEl0UserME (liftM m : SailME Unit α) := kume_of_ku (kr_to_ku hm)

private theorem integer_subrange_3 (x : Int) (h0 : 0 ≤ x) (h8 : x < 8) :
    integer_subrange x 2 0 = BitVec.ofNat 3 x.toNat := by
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem integer_subrange_4 (x : Int) (h0 : 0 ≤ x) (h16 : x < 16) :
    integer_subrange x 3 0 = BitVec.ofNat 4 x.toNat := by
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
         x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

local macro "kogme_step " t:term:max r0:term:max ctx:term:max hno32:term:max haa64:term:max : tactic => `(tactic| first
  | ev_beta | ev_jp | ev_hyp
  | (ev_last_head Bind.bind; first
      | (exact kogme_restore_trap $t $r0 $ctx)
      | (exact kogme_restore_trap_bind $t $r0 $ctx _)
      | (refine kogme_bind_readPmselr $t $r0 (fun _ _ => ?_))
      | (refine kogme_bind $t $r0 ?_ (fun _ => ?_); focus (first
          | exact kogme_pmuCounterMask $t $r0 $ctx $hno32 $haa64
          | exact kogme_getNumEventCounters $t $r0 $ctx
          | exact kogme_getNumEventCountersAccessible $t $r0 $ctx
          | exact kogme_x_set $t $r0 _
          | exact kogme_assert $t $r0 _ _ (by
              simp only [decide_eq_true_eq]
              simp_all only [beq_iff_eq]
              first
              | omega
              | (have hlt := (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get $r0)).isLt
                 have hne : (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get $r0)).toNat ≠ 31 := by
                   intro heq
                   have hbv : _get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get $r0) = 31#5 :=
                     BitVec.eq_of_toNat_eq heq
                   simp_all
                 omega))
          | (apply kogme_of_kr $t $r0 $ctx; first
              | exact kr_readReg _
              | exact kr_x_read _ _ (by omega) (by omega) (by decide)
              | exact kr_el2Enabled
              | exact kr_isInHost
              | exact kr_haveEL _
              | exact kr_checkNVCondsIfCurrentEL _ _ _ _ _)
          | (ev_last_head Pure.pure; exact kogme_pure $t $r0 _)
          | (ev_last_head ArmFull.sailThrow; exact kogme_throwUndef $t $r0)))
      | (refine kogme_bind $t $r0 ?_ (fun _ => ?_)))
  | (ev_last_head ite; first
      | (apply kogme_ite_false $t $r0 (by
            intro h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
            first | omega | (revert h; decide)))
      | (refine kogme_ite $t $r0 (fun _ => ?_) (fun _ => ?_)))
  | (ev_last_head Pure.pure; exact kogme_pure $t $r0 _)
  | (ev_last_head ArmFull.sailThrow; exact kogme_throwUndef $t $r0)
  | (ev_last_head liftM; first
      | exact kogme_x_set $t $r0 _
      | (apply kogme_of_kr $t $r0 $ctx; first
          | exact kr_readReg _
          | exact kr_x_read _ _ (by omega) (by omega) (by decide)
          | exact kr_el2Enabled
          | exact kr_isInHost
          | exact kr_haveEL _
          | exact kr_checkNVCondsIfCurrentEL _ _ _ _ _)))

local macro "kume_step" : tactic => `(tactic| first
  | ev_beta | ev_jp | ev_hyp
  | (ev_last_head Bind.bind; refine kume_bind ?_ (fun _ => ?_))
  | (ev_last_head ite; first
      | (refine kume_ite_false (by assumption) ?_)
      | (apply kume_ite_false (by
            intro h
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
              decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
              BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h
            grind))
      | (refine kume_join (fun _ => ?_) ?_)
      | (refine kume_ite (fun _ => ?_) (fun _ => ?_)))
  | (ev_last_head Pure.pure; exact kume_pure _)
  | (ev_last_head SailME.throw; exact kume_throw)
  | (ev_last_head PreSail.PreSailME.throw; exact kume_throw)
  | (ev_last_head liftM; apply kume_of_kr; first
      | (ev_last_head PreSail.readReg; exact kr_readReg _)
      | (ev_last_head ArmFull.readReg; exact kr_readReg _)
      | (ev_last_head ArmFull.Functions.X_read; exact kr_x_read _ _ (by omega) (by omega) (by decide))
      | (ev_last_head ArmFull.Functions.EL2Enabled; exact kr_el2Enabled)
      | (ev_last_head ArmFull.Functions.IsInHost; exact kr_isInHost)
      | (ev_last_head ArmFull.Functions.HaveEL; exact kr_haveEL _)
      | (ev_last_head ArmFull.Functions.AArch64_CheckNVCondsIfCurrentEL; exact kr_checkNVCondsIfCurrentEL _ _ _ _ _)
      | (ev_last_head ArmFull.Functions.DBGDSCRint_read; exact kr_dbgdscrint_read)
      | (ev_last_head ArmFull.Functions.DBGDSCRext_read; exact kr_dbgdscrext_read)
      | (ev_last_head ArmFull.Functions.EDSCR_read; exact kr_edscr_read))
  | (ev_last_head liftM; apply kume_of_ku; first
      | (ev_last_head ArmFull.Functions.X_set; exact ku_x_set _ _ _ (by omega) (by omega) (by decide))
      | (ev_last_head ArmFull.Functions.genRandomNum; exact ku_genRandomNum _)
      | (ev_last_head ArmFull.Functions.DBGDSCRint_write; exact ku_dbgdscrint_write _)
      | (ev_last_head ArmFull.Functions.DBGDSCRext_write; exact ku_dbgdscrext_write _)
      | (ev_last_head ArmFull.Functions.EDSCR_write; exact ku_edscr_write _)
      | (ev_last_head PreSail.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl))
      | (ev_last_head ArmFull.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl))))

local macro "ksmer_pre_step" : tactic => `(tactic| first
  | ev_beta | ev_jp | ev_hyp
  | (ev_last_head Bind.bind; refine ksmer_bind ?_ (fun _ => ?_))
  | (ev_last_head ite; refine ksmer_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_last_head Pure.pure; exact ksmer_pure _)
  | (ev_last_head ArmFull.sailThrow; exact ksmer_throwUndef)
  | (apply ksmer_of_ksr; first
      | ksr_mrs_leaf
      | (ev_last_head ArmFull.Functions.GetNumEventCounters; exact ksr_getNumEventCounters)
      | (ev_last_head ArmFull.Functions.AArch64_GetNumEventCountersAccessible; exact ksr_accessibleCounters)
      | (ev_last_head ArmFull.Functions.AArch64_SystemAccessTrap;
          exact ksr_trap _ _ (by decide) (by decide))))

local macro "sysRegRead_prefix " t:term:max s:term:max ctx:term:max : tactic => `(tactic| (
  unfold AArch64_SysRegRead
  refine ksra_sailME_run $s ?_
  repeat' (first
    | ev_beta | ev_jp | ev_hyp
    | (ev_last_head Bind.bind; first
        | (refine ksra_bind_x_read $t ?_)
        | (refine ksra_bind_readPstate ?_)
        | (refine ksra_bind_read $ctx ?_ (fun _ => ?_); focus ((repeat' ksmer_pre_step); done)))
    | (ev_last_head ite; first
        | (refine ksra_join_read $ctx ?_ ?_; focus ((repeat' ksmer_pre_step); done))
        | (refine ksra_ite (fun _ => ?_) (fun _ => ?_)))
    | (ev_last_head ArmFull.sailThrow; exact ksra_throwUndef)
    | (ev_last_head liftM; exact ksra_trap $ctx _ _ (by decide) (by decide)))))

set_option maxHeartbeats 800000 in
private theorem sysRegRead_pmxevcntr_el0 (t : BitVec 5) (s : State)
    (ctx : SysEl0Ctx s.regs) (hfgt : featureAt s.regs .FEAT_FGT = true)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (AArch64_SysRegRead 3 3 9 13 2 t.toNat s) := by
  sysRegRead_prefix t s ctx
  refine ksra_bind_pmxevcntr t ctx hfgt fun hsel_r0 => ?_
  repeat' (kogme_step t s.regs ctx hno32 haa64)

set_option maxHeartbeats 800000 in
private theorem sysRegRead_pmxevtyper_el0 (t : BitVec 5) (s : State)
    (ctx : SysEl0Ctx s.regs)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (AArch64_SysRegRead 3 3 9 13 1 t.toNat s) := by
  sysRegRead_prefix t s ctx
  refine ksra_bind_onlyGpr t ctx (autoGen_read_pmxevtyper_el0_onlyGpr _ t) fun _ => ?_
  repeat' (kogme_step t s.regs ctx hno32 haa64)

set_option maxHeartbeats 800000 in
private theorem sysRegRead_pmcr_el0 (t : BitVec 5) (s : State)
    (ctx : SysEl0Ctx s.regs)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (AArch64_SysRegRead 3 3 9 12 0 t.toNat s) := by
  sysRegRead_prefix t s ctx
  refine ksra_bind_onlyGpr t ctx (autoGen_read_pmcr_el0_onlyGpr _ t) fun _ => ?_
  repeat' (kogme_step t s.regs ctx hno32 haa64)

set_option maxHeartbeats 800000 in
private theorem sysRegRead_pmcntenset_el0 (t : BitVec 5) (s : State)
    (ctx : SysEl0Ctx s.regs)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (AArch64_SysRegRead 3 3 9 12 1 t.toNat s) := by
  sysRegRead_prefix t s ctx
  refine ksra_bind_onlyGpr t ctx (autoGen_read_pmcntenset_el0_onlyGpr _ t) fun _ => ?_
  repeat' (kogme_step t s.regs ctx hno32 haa64)

set_option maxHeartbeats 800000 in
private theorem sysRegRead_pmcntenclr_el0 (t : BitVec 5) (s : State)
    (ctx : SysEl0Ctx s.regs)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (AArch64_SysRegRead 3 3 9 12 2 t.toNat s) := by
  sysRegRead_prefix t s ctx
  refine ksra_bind_onlyGpr t ctx (autoGen_read_pmcntenclr_el0_onlyGpr _ t) fun _ => ?_
  repeat' (kogme_step t s.regs ctx hno32 haa64)

set_option maxHeartbeats 800000 in
private theorem sysRegRead_pmovsclr_el0 (t : BitVec 5) (s : State)
    (ctx : SysEl0Ctx s.regs)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (AArch64_SysRegRead 3 3 9 12 3 t.toNat s) := by
  sysRegRead_prefix t s ctx
  refine ksra_bind_onlyGpr t ctx (autoGen_read_pmovsclr_el0_onlyGpr _ t) fun _ => ?_
  repeat' (kogme_step t s.regs ctx hno32 haa64)

set_option maxHeartbeats 800000 in
private theorem sysRegRead_pmovsset_el0 (t : BitVec 5) (s : State)
    (ctx : SysEl0Ctx s.regs)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (AArch64_SysRegRead 3 3 9 14 3 t.toNat s) := by
  sysRegRead_prefix t s ctx
  refine ksra_bind_onlyGpr t ctx (autoGen_read_pmovsset_el0_onlyGpr _ t) fun _ => ?_
  repeat' (kogme_step t s.regs ctx hno32 haa64)

set_option maxHeartbeats 800000 in
private theorem sysRegRead_pmev_el0 (crm op2 : Int) (t : BitVec 5) (s : State)
    (hcrm : 0 ≤ crm ∧ crm < 16) (hop2 : 0 ≤ op2 ∧ op2 < 8)
    (hcrm8 : 8 ≤ crm) (hne31 : ¬(crm = 15 ∧ op2 = 7))
    (ctx : SysEl0Ctx s.regs)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (AArch64_SysRegRead 3 3 14 crm op2 t.toNat s) := by
  have hge8 : (integer_subrange crm 3 0).toNat ≥ 8 := by
    have hcases : crm = 8 ∨ crm = 9 ∨ crm = 10 ∨ crm = 11 ∨ crm = 12 ∨ crm = 13 ∨ crm = 14 ∨ crm = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hne31_bv : ¬(integer_subrange crm 3 0 = 15#4 ∧ integer_subrange op2 2 0 = 7#3) := by
    rw [integer_subrange_4 crm hcrm.1 hcrm.2, integer_subrange_3 op2 hop2.1 hop2.2]
    intro ⟨h1, h2⟩
    apply hne31
    have h1' := congrArg BitVec.toNat h1
    have h2' := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_ofNat] at h1' h2'
    omega
  sysRegRead_prefix t s ctx
  refine ksra_bind_onlyGpr t ctx (autoGen_read_pmev_onlyGpr _ _ _ t hge8 hne31_bv) fun _ => ?_
  repeat' (kogme_step t s.regs ctx hno32 haa64)

set_option maxHeartbeats 800000 in
private theorem sysRegRead_general_el0 (op0 op1 crn crm op2 : Int) (t : BitVec 5) (s : State)
    (hop0 : op0 = 2 ∨ op0 = 3) (hcrm : 0 ≤ crm ∧ crm < 16) (hop2 : 0 ≤ op2 ∧ op2 < 8)
    (h_mpam1 : ¬(op0 = 3 ∧ op1 = 0 ∧ crn = 10 ∧ crm = 5 ∧ op2 = 0))
    (h_mpam12 : ¬(op0 = 3 ∧ op1 = 5 ∧ crn = 10 ∧ crm = 5 ∧ op2 = 0))
    (h_mpam2 : ¬(op0 = 3 ∧ op1 = 4 ∧ crn = 10 ∧ crm = 5 ∧ op2 = 0))
    (h_pmbidr : ¬(op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 10 ∧ op2 = 7))
    (h_pmiset : ¬(op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ op2 = 1))
    (h_pmiclr : ¬(op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ op2 = 2))
    (h_isr : ¬(op0 = 3 ∧ op1 = 0 ∧ crn = 12 ∧ crm = 1 ∧ op2 = 0))
    (h_ccsidr : ¬(op0 = 3 ∧ op1 = 1 ∧ crn = 0 ∧ crm = 0 ∧ op2 = 0))
    (h_ccsidr2 : ¬(op0 = 3 ∧ op1 = 1 ∧ crn = 0 ∧ crm = 0 ∧ op2 = 2))
    (h_erxfr : ¬(op0 = 3 ∧ op1 = 0 ∧ crn = 5 ∧ crm = 4 ∧ op2 = 0))
    (h_dbgauth : ¬(op0 = 2 ∧ op1 = 0 ∧ crn = 7 ∧ crm = 14 ∧ op2 = 6))
    (h_hcr : ¬(op0 = 3 ∧ op1 = 4 ∧ crn = 1 ∧ crm = 1 ∧ op2 = 0))
    (h_brb : ¬(op0 = 2 ∧ op1 = 1 ∧ crn = 8))
    (h_pmxcntr : ¬(op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 2))
    (h_pmxtyper : ¬(op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 1))
    (h_pmcr : ¬(op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 0))
    (h_pmcntenset : ¬(op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 1))
    (h_pmcntenclr : ¬(op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 2))
    (h_pmovsclr : ¬(op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 3))
    (h_pmovsset : ¬(op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 14 ∧ op2 = 3))
    (h_pmev : ¬(op0 = 3 ∧ op1 = 3 ∧ crn = 14 ∧ 8 ≤ crm ∧ ¬(crm = 15 ∧ op2 = 7)))
    (ctx : SysEl0Ctx s.regs) :
    El0UserOK (AArch64_SysRegRead op0 op1 crn crm op2 t.toNat s) := by
  have ht0 : (0 : Int) ≤ (t.toNat : Int) := by omega
  have ht31 : (t.toNat : Int) ≤ 31 := by have := t.isLt; omega
  have hop0_bv : integer_subrange op0 1 0 = 2#2 ∨ integer_subrange op0 1 0 = 3#2 := by
    rcases hop0 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  sysRegRead_prefix t s ctx
  have hpmev_f := pmev_cond_false op0 op1 crn crm op2 hcrm hop2 h_pmev
  refine ksra_bind_kse_kume ctx (kse_autoGen_sysRegRead _ _ _ _ _ _ _ hop0_bv ht0 ht31) fun _ => ?_
  repeat' kume_step

set_option maxHeartbeats 800000 in
/-- Full-selector `AArch64_SysRegRead` satisfies `El0UserOK` at EL0 under `SysEl0Ctx`, `FEAT_FGT`,
`noAArch32Above`, and `FEAT_AA64EL0`. -/
theorem sysRegRead_el0UserOK (op0 op1 crn crm op2 : Int) (t : BitVec 5) (s : State)
    (hop0 : op0 = 2 ∨ op0 = 3)
    (hop1 : 0 ≤ op1 ∧ op1 < 8) (hcrn : 0 ≤ crn ∧ crn < 16)
    (hcrm : 0 ≤ crm ∧ crm < 16) (hop2 : 0 ≤ op2 ∧ op2 < 8)
    (ctx : SysEl0Ctx s.regs) (hfgt : featureAt s.regs .FEAT_FGT = true)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (AArch64_SysRegRead op0 op1 crn crm op2 t.toNat s) := by
  by_cases h_pmxcntr : op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 2
  · rcases h_pmxcntr with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact sysRegRead_pmxevcntr_el0 t s ctx hfgt hno32 haa64
  by_cases h_pmxtyper : op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 1
  · rcases h_pmxtyper with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact sysRegRead_pmxevtyper_el0 t s ctx hno32 haa64
  by_cases h_pmcr : op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 0
  · rcases h_pmcr with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact sysRegRead_pmcr_el0 t s ctx hno32 haa64
  by_cases h_pmcntenset : op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 1
  · rcases h_pmcntenset with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact sysRegRead_pmcntenset_el0 t s ctx hno32 haa64
  by_cases h_pmcntenclr : op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 2
  · rcases h_pmcntenclr with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact sysRegRead_pmcntenclr_el0 t s ctx hno32 haa64
  by_cases h_pmovsclr : op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 3
  · rcases h_pmovsclr with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact sysRegRead_pmovsclr_el0 t s ctx hno32 haa64
  by_cases h_pmovsset : op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 14 ∧ op2 = 3
  · rcases h_pmovsset with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact sysRegRead_pmovsset_el0 t s ctx hno32 haa64
  by_cases h_pmev : op0 = 3 ∧ op1 = 3 ∧ crn = 14 ∧ 8 ≤ crm ∧ ¬(crm = 15 ∧ op2 = 7)
  · rcases h_pmev with ⟨rfl, rfl, rfl, hcrm8, hne31⟩; exact sysRegRead_pmev_el0 crm op2 t s hcrm hop2 hcrm8 hne31 ctx hno32 haa64
  by_cases h_mpam1 : op0 = 3 ∧ op1 = 0 ∧ crn = 10 ∧ crm = 5 ∧ op2 = 0
  · rcases h_mpam1 with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_mpam1_el1_noOk _ _)
  by_cases h_mpam12 : op0 = 3 ∧ op1 = 5 ∧ crn = 10 ∧ crm = 5 ∧ op2 = 0
  · rcases h_mpam12 with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_mpam1_el12_noOk _ _)
  by_cases h_mpam2 : op0 = 3 ∧ op1 = 4 ∧ crn = 10 ∧ crm = 5 ∧ op2 = 0
  · rcases h_mpam2 with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_mpam2_el2_noOk _ _)
  by_cases h_pmbidr : op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 10 ∧ op2 = 7
  · rcases h_pmbidr with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_pmbidr_el1_noOk _ _)
  by_cases h_pmiset : op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ op2 = 1
  · rcases h_pmiset with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_pmintenset_el1_noOk _ _)
  by_cases h_pmiclr : op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ op2 = 2
  · rcases h_pmiclr with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_pmintenclr_el1_noOk _ _)
  by_cases h_isr : op0 = 3 ∧ op1 = 0 ∧ crn = 12 ∧ crm = 1 ∧ op2 = 0
  · rcases h_isr with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_isr_el1_noOk _ _)
  by_cases h_ccsidr : op0 = 3 ∧ op1 = 1 ∧ crn = 0 ∧ crm = 0 ∧ op2 = 0
  · rcases h_ccsidr with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_ccsidr_el1_noOk _ _)
  by_cases h_ccsidr2 : op0 = 3 ∧ op1 = 1 ∧ crn = 0 ∧ crm = 0 ∧ op2 = 2
  · rcases h_ccsidr2 with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_ccsidr2_el1_noOk _ _)
  by_cases h_erxfr : op0 = 3 ∧ op1 = 0 ∧ crn = 5 ∧ crm = 4 ∧ op2 = 0
  · rcases h_erxfr with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_erxfr_el1_noOk _ _)
  by_cases h_dbgauth : op0 = 2 ∧ op1 = 0 ∧ crn = 7 ∧ crm = 14 ∧ op2 = 6
  · rcases h_dbgauth with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_dbgauthstatus_el1_noOk _ _)
  by_cases h_hcr : op0 = 3 ∧ op1 = 4 ∧ crn = 1 ∧ crm = 1 ∧ op2 = 0
  · rcases h_hcr with ⟨rfl, rfl, rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_hcr_el2_noOk _ _)
  by_cases h_brb : op0 = 2 ∧ op1 = 1 ∧ crn = 8
  · rcases h_brb with ⟨rfl, rfl, rfl⟩; sysRegRead_prefix t s ctx; exact ksra_bind_noOk ctx (autoGen_read_brb_noOk _ _ _ _)
  exact sysRegRead_general_el0 op0 op1 crn crm op2 t s hop0 hcrm hop2
    h_mpam1 h_mpam12 h_mpam2 h_pmbidr h_pmiset h_pmiclr h_isr h_ccsidr h_ccsidr2
    h_erxfr h_dbgauth h_hcr h_brb h_pmxcntr h_pmxtyper h_pmcr h_pmcntenset h_pmcntenclr
    h_pmovsclr h_pmovsset h_pmev ctx

/-- Full-selector `Mrs.execute` satisfies `El0UserOK` at EL0. -/
theorem mrs_execute_el0UserOK (x : Mrs.Fields) (s : State)
    (ctx : SysEl0Ctx s.regs) (hfgt : featureAt s.regs .FEAT_FGT = true)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (Mrs.execute x s) := by
  have heq : Mrs.execute x s =
      AArch64_SysRegRead (2 + (x.o0.toNat : Int)) (x.op1.toNat : Int) (x.crn.toNat : Int)
        (x.crm.toNat : Int) (x.op2.toNat : Int) x.rt.toNat s := by
    unfold Mrs.execute execute_aarch64_instrs_system_register_system
    simp only [ite_true]
    rfl
  rw [heq]
  have ho0 : (2 + (x.o0.toNat : Int)) = 2 ∨ (2 + (x.o0.toNat : Int)) = 3 := by
    have := x.o0.isLt; omega
  exact sysRegRead_el0UserOK (2 + (x.o0.toNat : Int)) (x.op1.toNat : Int) (x.crn.toNat : Int)
    (x.crm.toNat : Int) (x.op2.toNat : Int) x.rt s ho0
    ⟨by omega, by have := x.op1.isLt; omega⟩
    ⟨by omega, by have := x.crn.isLt; omega⟩
    ⟨by omega, by have := x.crm.isLt; omega⟩
    ⟨by omega, by have := x.op2.isLt; omega⟩
    ctx hfgt hno32 haa64

/-- Full-selector `Mrs.execute` produces no model error at EL0. -/
theorem mrs_execute_noME (x : Mrs.Fields) (s : State)
    (ctx : SysEl0Ctx s.regs) (hfgt : featureAt s.regs .FEAT_FGT = true)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    NoME (Mrs.execute x) s :=
  noME_of_el0UserOK (mrs_execute_el0UserOK x s ctx hfgt hno32 haa64)

/-- Full-selector `Mrs.execute` produces no `Error_See` at EL0. -/
theorem mrs_execute_noSee (x : Mrs.Fields) (s : State)
    (ctx : SysEl0Ctx s.regs) (hfgt : featureAt s.regs .FEAT_FGT = true)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    NoSee (Mrs.execute x s) :=
  noSee_of_el0UserOK (mrs_execute_el0UserOK x s ctx hfgt hno32 haa64)

/-- Full-selector `Mrs.execute` avoids `Error_SError` at EL0. -/
theorem mrs_execute_avoidsSError (x : Mrs.Fields) (s : State)
    (ctx : SysEl0Ctx s.regs) (hfgt : featureAt s.regs .FEAT_FGT = true)
    (hno32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    AvoidsSErrorAt (Mrs.execute x) s :=
  avoidsSError_of_el0UserOK (mrs_execute_el0UserOK x s ctx hfgt hno32 haa64)


end IsaWitness.Std.UserView.Decode
end
