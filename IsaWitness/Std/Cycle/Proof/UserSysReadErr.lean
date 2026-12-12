/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.UserSysTok
public import IsaWitness.Std.Cycle.Proof.S3UserSysCallsT
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Base.Regs.GPR

/-!
# Error calls of the EL0 register reads (burn-5, pipeline A40 system ErrorCalls)

`MRS Xt, <reg>` for NZCV, TPIDR_EL0, TPIDRRO_EL0 (`Call.userSys (.read r t)`, terminal): the access check is a
no-op, the body is the register row (an optional EL2 fine-grained trap, `AArch64_SystemAccessTrap EL2 0x18`, then
the read into `Xt`), the NV check returns `false` at EL0. The row equations are copies of the private ones in
`S3UserSysRegBase`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private noncomputable def dczidPostFixup (t : Int) : SailM Unit := do
  let w118 ← readReg Register.PSTATE
  if (w118.EL == EL0) then
    let w119 ← IsInHost ()
    if w119 then do
      let w120 ← X_read t 64
      let w121 ← readReg Register.SCTLR_EL2
      X_set t 64 (BitVec.updateSubrange w120 4 4 (if (_get_SCTLR_EL2_Type_DZE w121 == 0#1) then 1#1 else 0#1))
    else do
      let w122 ← X_read t 64
      let w123 ← readReg Register.SCTLR_EL1
      if (_get_SCTLR_EL1_Type_DZE w123 == 0#1) then
        X_set t 64 (BitVec.updateSubrange w122 4 4 1#1)
      else do
        let w124 ← EL2Enabled ()
        if w124 then do
          let w125 ← readReg Register.HCR_EL2
          X_set t 64 (BitVec.updateSubrange w122 4 4 (if (_get_HCR_EL2_Type_TDZ w125 == 1#1) then 1#1 else 0#1))
        else
          X_set t 64 (BitVec.updateSubrange w122 4 4 0#1)
  else do
    let w127 ← readReg Register.PSTATE
    if (w127.EL == EL1) then do
      let w128 ← X_read t 64
      let w129 ← EL2Enabled ()
      if w129 then do
        let w130 ← readReg Register.HCR_EL2
        X_set t 64 (BitVec.updateSubrange w128 4 4 (if (_get_HCR_EL2_Type_TDZ w130 == 1#1) then 1#1 else 0#1))
      else
        X_set t 64 (BitVec.updateSubrange w128 4 4 0#1)
    else
      pure ()


private theorem sailME_run_lift {α : Type} (m : SailM α) :
    ArmFull.SailME.run (liftM m : ArmFull.SailME α α) = m := by
  funext s
  simp only [ArmFull.SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLift.monadLift,
    ExceptT.lift, ExceptT.run, ExceptT.mk, bind, EStateM.bind, Functor.map, EStateM.map]
  cases m s <;> rfl

private theorem autoGenRead_nzcv (el : BitVec 2) (t : Int) (s : IsaWitness.Std.State) :
    AArch64_AutoGen_SysRegRead el 3#2 3#3 4#4 0#3 2#4 t s =
      NZCV_SysRegRead_66dd3f91dc048279 el 3#2 3#3 4#4 0#3 2#4 t s := by
  have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 4#4 0#3 2#4 t s = .ok true s := rfl
  have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 4#4 0#3 2#4 t s = .ok true s := rfl
  have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 4#4 0#3 2#4 t s = .ok true s := rfl
  have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 4#4 0#3 2#4 t s =
      (do NZCV_SysRegRead_66dd3f91dc048279 el 3#2 3#3 4#4 0#3 2#4 t; pure false) s := by
    unfold AArch64_AutoGen_SysRegRead__seg3; rfl
  unfold AArch64_AutoGen_SysRegRead
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, ↓reduceIte]
  cases NZCV_SysRegRead_66dd3f91dc048279 el 3#2 3#3 4#4 0#3 2#4 t s <;> rfl

private theorem autoGenRead_dczid (el : BitVec 2) (t : Int) (s : IsaWitness.Std.State) :
    AArch64_AutoGen_SysRegRead el 3#2 3#3 0#4 7#3 0#4 t s =
      DCZID_EL0_SysRegRead_9bb2971f34b1558f el 3#2 3#3 0#4 7#3 0#4 t s := by
  have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 0#4 7#3 0#4 t s = .ok true s := rfl
  have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 0#4 7#3 0#4 t s = .ok true s := rfl
  have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 0#4 7#3 0#4 t s = .ok true s := rfl
  have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 0#4 7#3 0#4 t s =
      (do DCZID_EL0_SysRegRead_9bb2971f34b1558f el 3#2 3#3 0#4 7#3 0#4 t; pure false) s := by
    unfold AArch64_AutoGen_SysRegRead__seg3; rfl
  unfold AArch64_AutoGen_SysRegRead
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, ↓reduceIte]
  cases DCZID_EL0_SysRegRead_9bb2971f34b1558f el 3#2 3#3 0#4 7#3 0#4 t s <;> rfl

private theorem autoGenRead_tpidrro (el : BitVec 2) (t : Int) (s : IsaWitness.Std.State) :
    AArch64_AutoGen_SysRegRead el 3#2 3#3 13#4 3#3 0#4 t s =
      TPIDRRO_EL0_SysRegRead_914a0b925fac624e el 3#2 3#3 13#4 3#3 0#4 t s := by
  have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs5 : AArch64_AutoGen_SysRegRead__seg5 el 3#2 3#3 13#4 3#3 0#4 t s =
      (do TPIDRRO_EL0_SysRegRead_914a0b925fac624e el 3#2 3#3 13#4 3#3 0#4 t; pure false) s := by
    unfold AArch64_AutoGen_SysRegRead__seg5; rfl
  unfold AArch64_AutoGen_SysRegRead
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, hs4, hs5, ↓reduceIte]
  cases TPIDRRO_EL0_SysRegRead_914a0b925fac624e el 3#2 3#3 13#4 3#3 0#4 t s <;> rfl

private theorem autoGenRead_tpidr (el : BitVec 2) (t : Int) (s : IsaWitness.Std.State) :
    AArch64_AutoGen_SysRegRead el 3#2 3#3 13#4 2#3 0#4 t s =
      TPIDR_EL0_SysRegRead_512297cd575d98fa el 3#2 3#3 13#4 2#3 0#4 t s := by
  have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 13#4 2#3 0#4 t s = .ok true s := rfl
  have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 13#4 2#3 0#4 t s = .ok true s := rfl
  have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 13#4 2#3 0#4 t s = .ok true s := rfl
  have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 13#4 2#3 0#4 t s = .ok true s := rfl
  have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 3#3 13#4 2#3 0#4 t s = .ok true s := rfl
  have hs5 : AArch64_AutoGen_SysRegRead__seg5 el 3#2 3#3 13#4 2#3 0#4 t s =
      (do TPIDR_EL0_SysRegRead_512297cd575d98fa el 3#2 3#3 13#4 2#3 0#4 t; pure false) s := by
    unfold AArch64_AutoGen_SysRegRead__seg5; rfl
  unfold AArch64_AutoGen_SysRegRead
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, hs4, hs5, ↓reduceIte]
  cases TPIDR_EL0_SysRegRead_512297cd575d98fa el 3#2 3#3 13#4 2#3 0#4 t s <;> rfl

private theorem sysRegRead_eq_of_user (r : UserSysReg) (t : Nat) (s : IsaWitness.Std.State) :
    AArch64_SysRegRead r.op0.toNat r.op1.toNat r.crn.toNat r.crm.toNat r.op2.toNat t s =
      (do
        let _ ← X_read t 64
        let w ← readReg Register.PSTATE
        AArch64_AutoGen_SysRegRead w.EL r.op0 r.op1 r.crn r.op2 r.crm t
        if r == UserSysReg.dczid_el0 then dczidPostFixup t
        else do
          let b ← AArch64_CheckNVCondsIfCurrentEL r.op0.toNat r.op1.toNat r.crn.toNat r.crm.toNat r.op2.toNat
          if b then (do let w ← X_read t 64; X_set t 64 (BitVec.updateSubrange w 3 2 2#2)) else pure ())
        (bumpState 2896 (bumpState 2895 s)) := by
  obtain ⟨v1, hv1⟩ := undef_pure .int trivial (nextLabel 2895 s) (bumpState 2895 s)
  obtain ⟨v2, hv2⟩ := undef_pure .int trivial (nextLabel 2896 (bumpState 2895 s)) (bumpState 2896 (bumpState 2895 s))
  simp only [Undef.run] at hv1 hv2
  have isr3_2 : (integer_subrange 3 1 0 : BitVec 2) = 3#2 := rfl
  have isr3_3 : (integer_subrange 3 2 0 : BitVec 3) = 3#3 := rfl
  have isr7_3 : (integer_subrange 7 2 0 : BitVec 3) = 7#3 := rfl
  have isr0_4 : (integer_subrange 0 3 0 : BitVec 4) = 0#4 := rfl
  have close5 : ∀ (op0 op1 crn crm op2 : Int) (bop0 : BitVec 2) (bop1 : BitVec 3) (bcrn : BitVec 4)
      (bop2 : BitVec 3) (bcrm : BitVec 4),
      (op0 = 3 ∧ op1 = 3 ∧ ((crn = 13 ∧ crm = 0 ∧ (op2 = 2 ∨ op2 = 3)) ∨
        (crn = 4 ∧ crm = 2 ∧ op2 = 0) ∨ (crn = 4 ∧ crm = 4 ∧ (op2 = 0 ∨ op2 = 1)))) →
      bop0 = integer_subrange op0 1 0 → bop1 = integer_subrange op1 2 0 →
      bcrn = integer_subrange crn 3 0 → bop2 = integer_subrange op2 2 0 →
      bcrm = integer_subrange crm 3 0 →
      AArch64_SysRegRead op0 op1 crn crm op2 t s =
        (do
          let _ ← X_read t 64
          let w ← readReg Register.PSTATE
          AArch64_AutoGen_SysRegRead w.EL bop0 bop1 bcrn bop2 bcrm t
          let b ← AArch64_CheckNVCondsIfCurrentEL op0 op1 crn crm op2
          if b then (do let w ← X_read t 64; X_set t 64 (BitVec.updateSubrange w 3 2 2#2)) else pure ())
          (bumpState 2896 (bumpState 2895 s)) := by
    rintro op0 op1 crn crm op2 bop0 bop1 bcrn bop2 bcrm hcases rfl rfl rfl rfl rfl
    rcases hcases with ⟨rfl, rfl, ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩⟩
    all_goals
      unfold AArch64_SysRegRead
      simp only [Int.reduceBEq, Int.reduceSub, Int.reduceAdd,
        show (Sail.BitVec.castWidth (m := 3) (integer_subrange 0 3 1)) = 0#3 from rfl,
        BitVec.reduceBEq, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      simp only [sailME_bind_if, sailME_run_bind_lift,
        bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
      simp only [sailME_run_if, sailME_run_bind_lift, sailME_run_pure, sailM_bind_pure_unit]
      simp only [bind, EStateM.bind, occLabel_run, undefined_int_at, hv1, hv2]
  cases r
  · exact close5 3 3 13 0 2 3#2 3#3 13#4 2#3 0#4 (by decide) rfl rfl rfl rfl rfl
  · exact close5 3 3 13 0 3 3#2 3#3 13#4 3#3 0#4 (by decide) rfl rfl rfl rfl rfl
  · exact close5 3 3 4 2 0 3#2 3#3 4#4 0#3 2#4 (by decide) rfl rfl rfl rfl rfl
  · exact close5 3 3 4 4 0 3#2 3#3 4#4 0#3 4#4 (by decide) rfl rfl rfl rfl rfl
  · exact close5 3 3 4 4 1 3#2 3#3 4#4 1#3 4#4 (by decide) rfl rfl rfl rfl rfl
  · change AArch64_SysRegRead 3 3 0 0 7 (↑t) s =
      (do
        let _ ← X_read (↑t) 64
        let w ← readReg Register.PSTATE
        AArch64_AutoGen_SysRegRead w.EL 3#2 3#3 0#4 7#3 0#4 (↑t)
        dczidPostFixup (↑t))
        (bumpState 2896 (bumpState 2895 s))
    unfold AArch64_SysRegRead dczidPostFixup
    simp only [Int.reduceBEq, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    simp only [sailME_bind_if, sailME_run_bind_lift,
      bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
    simp only [sailME_run_if, sailME_run_bind_lift, sailME_run_lift, sailME_run_pure]
    simp only [bind, EStateM.bind, occLabel_run, undefined_int_at, hv1, hv2,
      isr3_2, isr3_3, isr0_4, isr7_3]


theorem runOK2_true {α : Type} {Is Iw E : State → Prop}
    {x : EStateM.Result (Sail.Error exception) State α} (h : RunOK2 Is Iw E x) : RunOK2 (fun _ => True) Iw E x := by
  cases x with
  | ok _ _ => trivial
  | error e t => cases e <;> exact h

theorem tok_bind_pure {r : State} {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : ∀ v, ∃ a, m v = .ok a v)
    (hk : ∀ v a, m v = .ok a v → ExecW r v → projRegs v = projRegs r →
      RunOK2 (ExecW r) (fun t => projRegs t = projRegs r) (TakenRegs r) (k a v)) : Tok r (m >>= k) := by
  intro v hv hp
  obtain ⟨a, e⟩ := hm v
  show RunOK2 _ _ _ (EStateM.bind m k v)
  simp only [EStateM.bind, e]
  exact hk v a e hv hp

theorem tok_bind_total {r : State} {α β : Type} {m : SailM α} {k : α → SailM β} (hm : Tok r m)
    (hk : ∀ a w, ExecW r w → ∃ b w', k a w = .ok b w' ∧ ExecW r w') : Tok r (m >>= k) := by
  intro v hv hp
  have h := hm v hv hp
  show RunOK2 _ _ _ (EStateM.bind m k v)
  unfold EStateM.bind
  cases e : m v with
  | ok a w =>
    rw [e] at h
    obtain ⟨b, w', ek, hw'⟩ := hk a w h
    show RunOK2 _ _ _ (k a w)
    rw [ek]
    exact hw'
  | error err w =>
    rw [e] at h
    show RunOK2 _ _ _ (EStateM.Result.error err w)
    cases err <;> exact h

theorem xset_total {r : State} (t : BitVec 5) (x : BitVec 64) (w : State) (hw : ExecW r w) :
    ∃ b w', X_set t.toNat 64 x w = .ok b w' ∧ ExecW r w' := by
  have h := pw_iff.1 (pw_x_set64 [] r t x) w hw
  rw [IsaWitness.Std.Regs.x_write64_total_spec t.toNat x w t.isLt] at h ⊢
  exact ⟨_, _, rfl, h⟩

private theorem nvConds_ok (reg : UserSysReg) (u : State) (hel0 : u.regs.PSTATE.EL = 0#2) :
    AArch64_CheckNVCondsIfCurrentEL reg.op0.toNat reg.op1.toNat reg.crn.toNat reg.crm.toNat reg.op2.toNat u =
      .ok false u := by
  unfold AArch64_CheckNVCondsIfCurrentEL HaveNVExt IsFeatureImplemented
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
  cases (Register.FeatureImpl.get u.regs)[Int.toNatChecked (num_of_Feature Feature.FEAT_NV)]! <;>
    simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure, PreSail.readReg_apply,
      Register.PSTATE, hel0, EL1, BitVec.reduceBEq, Bool.and_false]

/-- A non-DCZID read from the row's terminal obligation. -/
theorem read_errorOK_of_auto {W : Footprint} {r u : State} (reg : UserSysReg) (t : BitVec 5)
    (hne : (reg == UserSysReg.dczid_el0) = false)
    (hAuto : Tok r (AArch64_AutoGen_SysRegRead EL0 reg.op0 reg.op1 reg.crn reg.op2 reg.crm t.toNat))
    (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((Call.userSys (.read reg t)).run u) := by
  have hu : ExecW r u := hi.1.1.1
  have hp := projRegs_of_execInvP hi
  have hmain : Tok r (do
      let _ ← X_read t.toNat 64
      let w ← readReg Register.PSTATE
      AArch64_AutoGen_SysRegRead w.EL reg.op0 reg.op1 reg.crn reg.op2 reg.crm t.toNat
      if reg == UserSysReg.dczid_el0 then dczidPostFixup t.toNat
      else do
        let b ← AArch64_CheckNVCondsIfCurrentEL reg.op0.toNat reg.op1.toNat reg.crn.toNat reg.crm.toNat reg.op2.toNat
        if b then (do let w ← X_read t.toNat 64; X_set t.toNat 64 (BitVec.updateSubrange w 3 2 2#2)) else pure ()) := by
    refine tok_bind_pure (fun v => ⟨_, IsaWitness.Std.Regs.x_read64_total_spec t.toNat v t.isLt⟩) fun v _ _ hv hpv => ?_
    refine tok_bind_pure (fun v => ⟨_, readReg_PSTATE_run v⟩) (fun w a ea hw hpw => ?_) v hv hpv
    have hel0 : w.regs.PSTATE.EL = 0#2 := ((cycleExecReady_iff w).1 hw.1).1.user.el0
    rw [readReg_PSTATE_run] at ea
    obtain rfl := (EStateM.Result.ok.inj ea).1
    rw [hel0, hne]
    refine tok_bind_total hAuto (fun _ x hx => ?_) w hw hpw
    simp only [Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind,
      nvConds_ok reg x (((cycleExecReady_iff x).1 hx.1).1.user.el0), pure, EStateM.pure]
    exact ⟨_, _, rfl, hx⟩
  change RunOK2 _ _ _ ((reg.access t true) u)
  unfold UserSysReg.access
  simp only [bind, EStateM.bind, checkSystemAccess_run hi.1, ite_true]
  change RunOK2 _ _ _
    (AArch64_SysRegRead reg.op0.toNat reg.op1.toNat reg.crn.toNat reg.crm.toNat reg.op2.toNat t.toNat u)
  rw [sysRegRead_eq_of_user reg t.toNat u]
  exact runOK2_true (hmain _ (execW_same (s := u) rfl rfl rfl hu)
    ((projRegs_congr (m1 := bumpState 2896 (bumpState 2895 u)) (m2 := u) rfl).trans hp))

theorem tok_tpidr_auto {r : State} (t : BitVec 5) :
    Tok r (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 13#4 2#3 0#4 t.toNat) := by
  intro u hu hp
  rw [autoGenRead_tpidr EL0 t.toNat u]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hu.1).1.user.el0
  unfold TPIDR_EL0_SysRegRead_512297cd575d98fa
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  exact tok_fgtTrap_branch _ _ _
    (tok_bind_pure (fun v => ⟨_, rfl⟩) fun w _ _ hw _ => by
      obtain ⟨b, w', e, hw'⟩ := xset_total t _ w hw
      rw [e]; exact hw') u hu hp

theorem tok_tpidrro_auto {r : State} (t : BitVec 5) :
    Tok r (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 13#4 3#3 0#4 t.toNat) := by
  intro u hu hp
  rw [autoGenRead_tpidrro EL0 t.toNat u]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hu.1).1.user.el0
  unfold TPIDRRO_EL0_SysRegRead_914a0b925fac624e
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  exact tok_fgtTrap_branch _ _ _
    (tok_bind_pure (fun v => ⟨_, rfl⟩) fun w _ _ hw _ => by
      obtain ⟨b, w', e, hw'⟩ := xset_total t _ w hw
      rw [e]; exact hw') u hu hp

theorem tok_nzcv_auto {r : State} (t : BitVec 5) :
    Tok r (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 4#4 0#3 2#4 t.toNat) := by
  intro u hu hp
  rw [autoGenRead_nzcv EL0 t.toNat u]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hu.1).1.user.el0
  unfold NZCV_SysRegRead_66dd3f91dc048279
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  obtain ⟨b, w', e, hw'⟩ := xset_total t _ u hu
  rw [e]; exact hw'

/-- Total in `ExecW r`: every run returns, in `ExecW r`. -/
@[expose] def Tw (r : State) {α : Type} (m : SailM α) : Prop :=
  ∀ w, ExecW r w → ∃ a w', m w = .ok a w' ∧ ExecW r w'

theorem tw_bind {r : State} {α β : Type} {m : SailM α} {k : α → SailM β} (hm : Tw r m)
    (hk : ∀ a, Tw r (k a)) : Tw r (m >>= k) := by
  intro w hw
  obtain ⟨a, w', e, hw'⟩ := hm w hw
  obtain ⟨b, w'', e', hw''⟩ := hk a w' hw'
  refine ⟨b, w'', ?_, hw''⟩
  show EStateM.bind m k w = _
  simp only [EStateM.bind, e, e']

theorem tw_ite {r : State} {α : Type} (c : Bool) {t e : SailM α} (ht : Tw r t) (he : Tw r e) :
    Tw r (if c then t else e) := by
  cases c
  · exact he
  · exact ht

theorem tw_pure {r : State} {α : Type} (a : α) : Tw r (pure a : SailM α) := fun w hw => ⟨a, w, rfl, hw⟩

theorem tw_readReg {r : State} {α : Type} (R : RegisterRef Regs α) : Tw r (readReg R : SailM α) :=
  fun w hw => ⟨_, w, rfl, hw⟩

theorem tw_xread {r : State} (t : BitVec 5) : Tw r (X_read t.toNat 64) := fun w hw =>
  ⟨_, w, IsaWitness.Std.Regs.x_read64_total_spec t.toNat w t.isLt, hw⟩

theorem tw_xset {r : State} (t : BitVec 5) (x : BitVec 64) : Tw r (X_set t.toNat 64 x) :=
  fun w hw => xset_total t x w hw

theorem tw_isInHost {r : State} : Tw r (IsInHost ()) := fun w hw => by
  have hU := ((cycleExecReady_iff w).1 hw.1).1.user
  rw [SimdAccess.isInHost_run w hU.el0 hU.noAArch32Above hU.aa64el0]
  have ⟨hr, hm, ht⟩ := bumpsState_same' (SimdAccess.hostSites w.regs) w
  exact ⟨_, _, rfl, execW_same hr hm ht hw⟩

theorem tw_el2Enabled {r : State} : Tw r (EL2Enabled ()) := fun w hw => by
  have hU := ((cycleExecReady_iff w).1 hw.1).1.user
  rw [Regime.el2Enabled_run w, SimdAccess.el2EnabledSites w hU.noAArch32Above hU.aa64el0]
  have ⟨hr, hm, ht⟩ := bumpsState_same' (SimdAccess.el2Sites w.regs) w
  exact ⟨_, _, rfl, execW_same hr hm ht hw⟩

private theorem tw_dczidPostFixup {r : State} (t : BitVec 5) : Tw r (dczidPostFixup t.toNat) := by
  unfold dczidPostFixup
  refine tw_bind (tw_readReg _) fun w118 => tw_ite _ ?_ ?_
  · refine tw_bind tw_isInHost fun h => tw_ite _ ?_ ?_
    · exact tw_bind (tw_xread t) fun _ => tw_bind (tw_readReg _) fun _ => tw_xset t _
    · refine tw_bind (tw_xread t) fun _ => tw_bind (tw_readReg _) fun _ => tw_ite _ (tw_xset t _) ?_
      exact tw_bind tw_el2Enabled fun _ => tw_ite _ (tw_bind (tw_readReg _) fun _ => tw_xset t _) (tw_xset t _)
  · refine tw_bind (tw_readReg _) fun _ => tw_ite _ ?_ (tw_pure ())
    exact tw_bind (tw_xread t) fun _ => tw_bind tw_el2Enabled fun _ =>
      tw_ite _ (tw_bind (tw_readReg _) fun _ => tw_xset t _) (tw_xset t _)

theorem tok_dczid_auto {r : State} (t : BitVec 5) :
    Tok r (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 0#4 7#3 0#4 t.toNat) := by
  intro u hu hp
  rw [autoGenRead_dczid EL0 t.toNat u]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hu.1).1.user.el0
  unfold DCZID_EL0_SysRegRead_9bb2971f34b1558f
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  exact tok_fgtTrap_branch _ _ _
    (tok_bind_pure (fun v => ⟨_, rfl⟩) fun w _ _ hw _ => by
      obtain ⟨b, w', e, hw'⟩ := xset_total t _ w hw
      rw [e]; exact hw') u hu hp

/-- `MRS Xt, DCZID_EL0`. -/
theorem read_dczid_errorOK {W : Footprint} {r u : State} (t : BitVec 5) (hi : ExecInvP W r u) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
      ((Call.userSys (.read .dczid_el0 t)).run u) := by
  have hu : ExecW r u := hi.1.1.1
  have hp := projRegs_of_execInvP hi
  have hmain : Tok r (do
      let _ ← X_read t.toNat 64
      let w ← readReg Register.PSTATE
      AArch64_AutoGen_SysRegRead w.EL UserSysReg.dczid_el0.op0 UserSysReg.dczid_el0.op1 UserSysReg.dczid_el0.crn
        UserSysReg.dczid_el0.op2 UserSysReg.dczid_el0.crm t.toNat
      if UserSysReg.dczid_el0 == UserSysReg.dczid_el0 then dczidPostFixup t.toNat
      else do
        let b ← AArch64_CheckNVCondsIfCurrentEL UserSysReg.dczid_el0.op0.toNat UserSysReg.dczid_el0.op1.toNat
          UserSysReg.dczid_el0.crn.toNat UserSysReg.dczid_el0.crm.toNat UserSysReg.dczid_el0.op2.toNat
        if b then (do let w ← X_read t.toNat 64; X_set t.toNat 64 (BitVec.updateSubrange w 3 2 2#2)) else pure ()) := by
    refine tok_bind_pure (fun v => ⟨_, IsaWitness.Std.Regs.x_read64_total_spec t.toNat v t.isLt⟩) fun v _ _ hv hpv => ?_
    refine tok_bind_pure (fun v => ⟨_, readReg_PSTATE_run v⟩) (fun w a ea hw hpw => ?_) v hv hpv
    have hel0 : w.regs.PSTATE.EL = 0#2 := ((cycleExecReady_iff w).1 hw.1).1.user.el0
    rw [readReg_PSTATE_run] at ea
    obtain rfl := (EStateM.Result.ok.inj ea).1
    rw [hel0]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact tok_bind_total (tok_dczid_auto t) (fun _ x hx => tw_dczidPostFixup t x hx) w hw hpw
  change RunOK2 _ _ _ ((UserSysReg.dczid_el0.access t true) u)
  unfold UserSysReg.access
  simp only [bind, EStateM.bind, checkSystemAccess_run hi.1, ite_true]
  change RunOK2 _ _ _
    (AArch64_SysRegRead UserSysReg.dczid_el0.op0.toNat UserSysReg.dczid_el0.op1.toNat UserSysReg.dczid_el0.crn.toNat
      UserSysReg.dczid_el0.crm.toNat UserSysReg.dczid_el0.op2.toNat t.toNat u)
  rw [sysRegRead_eq_of_user UserSysReg.dczid_el0 t.toNat u]
  exact runOK2_true (hmain _ (execW_same (s := u) rfl rfl rfl hu)
    ((projRegs_congr (m1 := bumpState 2896 (bumpState 2895 u)) (m2 := u) rfl).trans hp))

end
end IsaWitness.Std.Cycle.Proof
