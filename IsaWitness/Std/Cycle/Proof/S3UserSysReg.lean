/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Kit.Debug.Internal.SysTablePmu
import all IsaWitness.Std.Kit.Debug.Internal.SysTablePmu
public import IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Model.Run
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Base.Regs.GPR

/-!
# S3 Gap 12 (`AArch64_CheckSystemAccess` & non-FP `UserSysOp.read` / `UserSysOp.write`)

1. `ps_checkSystemAccess`: `AArch64_CheckSystemAccess` is a pure no-op (`Ps W sX`) under `ExecFrame`
   (`HaveTME () = false`). Shared by all `UserSysOp` constructors (`read`, `write`, `keyed`, `dcZva`, `msrImm`).
2. `userSysRead_nzcv_pt`, `userSysRead_tpidr_pt`, `userSysRead_tpidrro_pt`, `userSysRead_dczid_pt`:
   terminal-call `Pt W sX` obligations for the 4 non-FP `UserSysReg` reads.
3. `userSysWrite_nzcv_pt`, `userSysWrite_tpidr_pt`:
   terminal-call `Pt W sX` obligations for the 2 writable non-FP `UserSysReg` writes.
4. `s3_userSysReg_sat`: non-vacuous witness on `execInv_pilot`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## Shared `Ps` / `Pt` / `Pw` helpers for system-register calls -/

/-- `AArch64_CheckSystemAccess` is a pure no-op under `ExecInvW W sX`, since `ExecFrame` implies
`HaveTME () = false`. -/
theorem ps_checkSystemAccess (W : Footprint) (sX : IsaWitness.Std.State)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (read : BitVec 1) :
    Ps W sX (AArch64_CheckSystemAccess op0 op1 crn crm op2 rt read) := by
  refine ps_iff.2 fun u hI => ?_
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hTme : HaveTME () u = .ok false u := by
    unfold HaveTME IsFeatureImplemented
    simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
    change EStateM.Result.ok (featureAt u.regs .FEAT_TME) u = EStateM.Result.ok false u
    rw [hNoTme]
  unfold AArch64_CheckSystemAccess
  simp only [bind, EStateM.bind, pure, EStateM.pure, hTme, Bool.false_eq_true, ↓reduceIte]
  exact hI

private theorem ps_haveEL (W : Footprint) (sX : IsaWitness.Std.State) (el : BitVec 2) :
    Ps W sX (HaveEL el) :=
  ps_iff.2 fun u hI => by
    rw [Regime.haveEL_run el u]
    exact hI

theorem ps_isFeatureImplemented (W : Footprint) (sX : IsaWitness.Std.State) (f : Feature) :
    Ps W sX (IsFeatureImplemented f) :=
  ps_iff.2 fun u hI => by
    unfold IsFeatureImplemented
    simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
    exact hI

private theorem bumpsState_same (ks : List Nat) (s : IsaWitness.Std.State) :
    (BtiStep.bumpsState ks s).regs = s.regs ∧
    (BtiStep.bumpsState ks s).mem = s.mem ∧
    (BtiStep.bumpsState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

private theorem pw_isFeatureImplemented (W : Footprint) (sX : IsaWitness.Std.State) (f : Feature) :
    Pw W sX (IsFeatureImplemented f) :=
  pw_iff.2 fun u hW => by
    unfold IsFeatureImplemented
    simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
    exact hW

theorem ps_el2Enabled (W : Footprint) (sX : IsaWitness.Std.State) :
    Ps W sX (EL2Enabled ()) :=
  ps_iff.2 fun u hI => by
    have hU := ((cycleExecReady_iff u).1 hI.1.1.1).1.user
    rw [Regime.el2Enabled_run u, SimdAccess.el2EnabledSites u hU.noAArch32Above hU.aa64el0]
    have ⟨hr, hm, ht⟩ := bumpsState_same (SimdAccess.el2Sites u.regs) u
    exact execInvW_same hr hm ht hI

theorem pw_el2Enabled (W : Footprint) (sX : IsaWitness.Std.State) :
    Pw W sX (EL2Enabled ()) :=
  pw_iff.2 fun u hW => by
    have hU := ((cycleExecReady_iff u).1 hW.1).1.user
    rw [Regime.el2Enabled_run u, SimdAccess.el2EnabledSites u hU.noAArch32Above hU.aa64el0]
    have ⟨hr, hm, ht⟩ := bumpsState_same (SimdAccess.el2Sites u.regs) u
    exact execW_same hr hm ht hW

private theorem pw_isInHost (W : Footprint) (sX : IsaWitness.Std.State) :
    Pw W sX (IsInHost ()) :=
  pw_iff.2 fun u hW => by
    have hU := ((cycleExecReady_iff u).1 hW.1).1.user
    rw [SimdAccess.isInHost_run u hU.el0 hU.noAArch32Above hU.aa64el0]
    have ⟨hr, hm, ht⟩ := bumpsState_same (SimdAccess.hostSites u.regs) u
    exact execW_same hr hm ht hW

theorem ps_x_read64 (W : Footprint) (sX : IsaWitness.Std.State) (t : BitVec 5) :
    Ps W sX (X_read t.toNat 64) :=
  ps_iff.2 fun u hI => by
    rw [IsaWitness.Std.Regs.x_read64_total_spec t.toNat u t.isLt]
    exact hI

theorem pw_x_read64 (W : Footprint) (sX : IsaWitness.Std.State) (t : BitVec 5) :
    Pw W sX (X_read t.toNat 64) :=
  pw_iff.2 fun u hW => by
    rw [IsaWitness.Std.Regs.x_read64_total_spec t.toNat u t.isLt]
    exact hW

private theorem frames_gpr_set (n : Nat) (hn : n < 31) (v : BitVec 64) :
    Footprint.Frames [.gpr ⟨n, hn⟩] (fun r => { r with gpr := r.gpr.set n v }) := by
  intro r
  cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]
  congr 1
  apply Vector.ext
  intro i hi
  by_cases h : i = n
  · subst h; simp
  · simp

theorem execW_of_frames {sX u : IsaWitness.Std.State} (l : Loc) (f : Regs → Regs)
    (hFrames : Footprint.Frames [l] f)
    (hReady : ∀ k ∈ readyLocs, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false)
    (hExec : ∀ k ∈ execFrameLocs, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false)
    (hKmc : ∀ k ∈ kmcLocs, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false)
    (hTrans : ∀ k ∈ ArchFacts.translationControlLocs, ∀ m ∈ ([l] : Footprint),
      UserView.LocAlg.overlap k m = false)
    (hIt : ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap (.field .ShouldAdvanceIT) m = false)
    (hW : ExecW sX u) :
    ExecW sX { u with regs := f u.regs } := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hW
  have dis : ∀ {ls : List Loc},
      (∀ k ∈ ls, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false) →
      Agree ls u.regs (f u.regs) :=
    fun hd k hk => UserView.LocAlg.agreeAt_symm (UserView.LocAlg.frames_unchanged hFrames (hd k hk) u.regs)
  refine ⟨cycleExecReady_frames_disjoint _ _ hFrames u hReady h1,
    execFrame_frames_disjoint _ _ hFrames hExec u.regs h2,
    kmc_of_agree (dis hKmc) h3, ?_, ?_, Cycle.takenInv_congr (e := u) rfl rfl h6⟩
  · have a := dis (ls := [.field .ShouldAdvanceIT]) (by simpa using hIt)
    have h := congrArg (fun q : Regs => q.ShouldAdvanceIT) (a _ (List.mem_singleton_self _))
    simp only [Loc.copy] at h
    rw [show Register.ShouldAdvanceIT.get (f u.regs) =
      Register.ShouldAdvanceIT.get u.regs from h.symm]
    exact h4
  · intro va
    rw [← h5 va]
    exact ArchFacts.cfgAtControlLocal u _ va (dis hTrans)

private theorem gpr_disj_ready :
    ∀ (i : Fin 31), ∀ k ∈ readyLocs, ∀ m ∈ ([.gpr i] : Footprint), UserView.LocAlg.overlap k m = false := by
  decide +kernel

private theorem gpr_disj_exec :
    ∀ (i : Fin 31), ∀ k ∈ execFrameLocs, ∀ m ∈ ([.gpr i] : Footprint), UserView.LocAlg.overlap k m = false := by
  decide +kernel

private theorem gpr_disj_kmc :
    ∀ (i : Fin 31), ∀ k ∈ kmcLocs, ∀ m ∈ ([.gpr i] : Footprint), UserView.LocAlg.overlap k m = false := by
  decide +kernel

private theorem gpr_disj_trans :
    ∀ (i : Fin 31), ∀ k ∈ ArchFacts.translationControlLocs, ∀ m ∈ ([.gpr i] : Footprint),
      UserView.LocAlg.overlap k m = false := by
  decide +kernel

private theorem gpr_disj_it :
    ∀ (i : Fin 31), ∀ m ∈ ([.gpr i] : Footprint),
      UserView.LocAlg.overlap (.field .ShouldAdvanceIT) m = false := by
  decide +kernel

theorem pw_x_set64 (W : Footprint) (sX : IsaWitness.Std.State) (t : BitVec 5) (v : BitVec 64) :
    Pw W sX (X_set t.toNat 64 v) :=
  pw_iff.2 fun u hW => by
    rw [IsaWitness.Std.Regs.x_write64_total_spec t.toNat v u t.isLt]
    by_cases h31 : t.toNat = 31
    · simp only [h31, ↓reduceIte]
      exact hW
    · simp only [h31, ↓reduceIte]
      have hlt : t.toNat < 31 := by have := t.isLt; omega
      have hSet : u.regs.gpr.setIfInBounds t.toNat v = u.regs.gpr.set t.toNat v hlt := by
        rcases u.regs.gpr with ⟨arr, hsz⟩
        simp [Vector.setIfInBounds, Vector.set, Array.setIfInBounds, hsz, hlt]
      rw [hSet]
      exact execW_of_frames (.gpr ⟨t.toNat, hlt⟩) (fun r => { r with gpr := r.gpr.set t.toNat v })
        (frames_gpr_set t.toNat hlt v)
        (gpr_disj_ready ⟨t.toNat, hlt⟩) (gpr_disj_exec ⟨t.toNat, hlt⟩)
        (gpr_disj_kmc ⟨t.toNat, hlt⟩) (gpr_disj_trans ⟨t.toNat, hlt⟩)
        (gpr_disj_it ⟨t.toNat, hlt⟩) hW

theorem pt_x_set64 (W : Footprint) (sX : IsaWitness.Std.State) (t : BitVec 5) (v : BitVec 64) :
    Pt W sX (X_set t.toNat 64 v) :=
  pt_iff.2 fun u hI => pw_iff.1 (pw_x_set64 W sX t v) u hI.1.1

private theorem pw_checkNVConds_user (W : Footprint) (sX : IsaWitness.Std.State) (r : UserSysReg) :
    Pw W sX (AArch64_CheckNVCondsIfCurrentEL r.op0.toNat r.op1.toNat r.crn.toNat r.crm.toNat r.op2.toNat) :=
  pw_iff.2 fun u hW => by
    have hel0 : u.regs.PSTATE.EL = 0#2 := ((cycleExecReady_iff u).1 hW.1).1.user.el0
    have hRun : AArch64_CheckNVCondsIfCurrentEL r.op0.toNat r.op1.toNat r.crn.toNat r.crm.toNat r.op2.toNat u =
        .ok false u := by
      unfold AArch64_CheckNVCondsIfCurrentEL HaveNVExt IsFeatureImplemented
      simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
      cases (Register.FeatureImpl.get u.regs)[Int.toNatChecked (num_of_Feature Feature.FEAT_NV)]! <;>
        simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure, PreSail.readReg_apply,
          Register.PSTATE, hel0, EL1, BitVec.reduceBEq, Bool.and_false]
    rw [hRun]; exact hW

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

private theorem pw_dczidPostFixup (W : Footprint) (sX : IsaWitness.Std.State) (t : BitVec 5) :
    Pw W sX (dczidPostFixup t.toNat) := by
  refine pw_iff.2 fun u hW => ?_
  have hel0 : u.regs.PSTATE.EL = 0#2 := ((cycleExecReady_iff u).1 hW.1).1.user.el0
  unfold dczidPostFixup
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, EL0, beq_self_eq_true, ↓reduceIte]
  refine pw_iff.1 (pw_bind (pw_isInHost W sX) fun inHost => ?_) u hW
  cases inHost
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine pw_bind (pw_x_read64 W sX t) fun w122 =>
      pw_bind (pw_readReg Register.SCTLR_EL1) fun w123 =>
        pw_ite _ (pw_x_set64 W sX t _)
          (pw_bind (pw_el2Enabled W sX) fun el2 =>
            pw_ite _ (pw_bind (pw_readReg Register.HCR_EL2) fun w125 => pw_x_set64 W sX t _)
              (pw_x_set64 W sX t _))
  · simp only [↓reduceIte]
    refine pw_bind (pw_x_read64 W sX t) fun w120 =>
      pw_bind (pw_readReg Register.SCTLR_EL2) fun w121 =>
        pw_x_set64 W sX t _

theorem sailME_run_pure {α : Type} (a : α) :
    ArmFull.SailME.run (pure a : ArmFull.SailME α α) = pure a := by
  funext s; rfl

private theorem sailME_run_lift {α : Type} (m : SailM α) :
    ArmFull.SailME.run (liftM m : ArmFull.SailME α α) = m := by
  funext s
  simp only [ArmFull.SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLift.monadLift,
    ExceptT.lift, ExceptT.run, ExceptT.mk, bind, EStateM.bind, Functor.map, EStateM.map]
  cases m s <;> rfl

theorem sailME_run_bind_lift {α β : Type} (m : SailM α) (k : α → ArmFull.SailME β β) :
    ArmFull.SailME.run ((liftM m : ArmFull.SailME β α) >>= k) = (m >>= fun a => ArmFull.SailME.run (k a)) := by
  funext s
  simp only [ArmFull.SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLift.monadLift,
    ExceptT.lift, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
    bind, EStateM.bind, Functor.map, EStateM.map]
  cases m s <;> rfl

theorem sailME_run_if {α : Type} (c : Bool) (t e : ArmFull.SailME α α) :
    ArmFull.SailME.run (if c then t else e) =
      if c then ArmFull.SailME.run t else ArmFull.SailME.run e := by
  cases c <;> rfl

theorem sailM_bind_pure_unit (m : SailM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s; simp only [bind, EStateM.bind, pure, EStateM.pure]; cases m s <;> rfl

theorem sailME_bind_if {ρ α β : Type} (c : Bool) (t e : ArmFull.SailME ρ α)
    (k : α → ArmFull.SailME ρ β) :
    ((if c then t else e) >>= k) = (if c then (t >>= k) else (e >>= k)) := by
  cases c <;> rfl

private theorem pt_fgtTrap_branch {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (fgtEn bit : BitVec 1) (k : SailM Unit)
    (hk : Pt W sX k) :
    Pt W sX (do
      let b ← (do
        (pure ((← do
          if ((← do
               if ((← do
                    if ((← do (EL2Enabled ())) : Bool)
                    then
                      (do
                        let w__4 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                        let w__5 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                        (pure (((((_get_HCR_EL2_Type_E2H w__4) +++ (_get_HCR_EL2_Type_TGE w__5)) != 0b11#2) : Bool))))
                    else (pure false)) : Bool)
               then (do (IsFeatureImplemented Feature.FEAT_FGT))
               else (pure false)) : Bool)
          then
            (do
              (pure ((← do
                    let w__9 ← (( do (HaveEL EL3) ) : SailM Bool )
                    (pure (((! w__9) : Bool)))) || ((fgtEn == 1#1) : Bool))))
          else (pure false)) && ((bit == 1#1) : Bool))) : SailM Bool)
      if b then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) else k) := by
  refine pt_iff.2 fun u hI => ?_
  have hU := ((cycleExecReady_iff u).1 hI.1.1.1).1.user
  have hSites := SimdAccess.el2EnabledSites u hU.noAArch32Above hU.aa64el0
  have ⟨hr, hm, ht⟩ := bumpsState_same (SimdAccess.el2Sites u.regs) u
  let v := BtiStep.bumpsState (SimdAccess.el2Sites u.regs) u
  have hIv : ExecInvW W sX v := execInvW_same hr hm ht hI
  have hStep : (do
      let b ← (do
        (pure ((← do
          if ((← do
               if ((← do
                    if ((← do (EL2Enabled ())) : Bool)
                    then
                      (do
                        let w__4 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                        let w__5 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                        (pure (((((_get_HCR_EL2_Type_E2H w__4) +++ (_get_HCR_EL2_Type_TGE w__5)) != 0b11#2) : Bool))))
                    else (pure false)) : Bool)
               then (do (IsFeatureImplemented Feature.FEAT_FGT))
               else (pure false)) : Bool)
          then
            (do
              (pure ((← do
                    let w__9 ← (( do (HaveEL EL3) ) : SailM Bool )
                    (pure (((! w__9) : Bool)))) || ((fgtEn == 1#1) : Bool))))
          else (pure false)) && ((bit == 1#1) : Bool))) : SailM Bool)
      if b then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) else k) u =
      (if ((if (if (if SimdAccess.el2At u.regs then
              ((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get v.regs) +++
                _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get v.regs)) != 0b11#2)
            else false)
          then featureAt v.regs .FEAT_FGT else false)
        then ((!Regime.haveEL v.regs EL3) || (fgtEn == 1#1)) else false) && (bit == 1#1))
      then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) else k) v := by
    simp only [bind, EStateM.bind, pure, Regime.el2Enabled_run, hSites]
    cases SimdAccess.el2At u.regs
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; rfl
    · simp only [↓reduceIte, EStateM.bind, EStateM.pure, PreSail.readReg_apply]
      cases ((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get v.regs) +++
        _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get v.regs)) != 0b11#2)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; rfl
      · simp only [↓reduceIte, IsFeatureImplemented, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
        change _ = (if ((if (Register.FeatureImpl.get v.regs)[Int.toNatChecked (num_of_Feature Feature.FEAT_FGT)]! then
            (!Regime.haveEL v.regs EL3 || (fgtEn == 1#1)) else false) && (bit == 1#1))
          then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) else k) v
        cases (Register.FeatureImpl.get v.regs)[Int.toNatChecked (num_of_Feature Feature.FEAT_FGT)]!
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; rfl
        · simp only [↓reduceIte, EStateM.bind, EStateM.pure, Regime.haveEL_run]; rfl
  rw [hStep]
  cases hel2 : SimdAccess.el2At u.regs
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact pt_iff.1 hk v hIv
  · have h32v : Regime.noAArch32Above v.regs := by rw [hr]; exact hU.noAArch32Above
    have h64v : featureAt v.regs .FEAT_AA64EL0 = true := by rw [hr]; exact hU.aa64el0
    have hel2v : (Regime.el2Enabled v).1 = true := by
      rw [SimdAccess.el2EnabledSites _ h32v h64v, hr]; exact hel2
    simp only [↓reduceIte]
    cases ((if (if ((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get v.regs) +++
          _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get v.regs)) != 0b11#2)
        then featureAt v.regs .FEAT_FGT else false)
      then ((!Regime.haveEL v.regs EL3) || (fgtEn == 1#1)) else false) && (bit == 1#1))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact pt_iff.1 hk v hIv
    · simp only [↓reduceIte]
      have hTrap := systemAccessTrap_runOK2 hW ha64 hIv EL2 (BitVec.toNat 0x18#8)
        (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, hel2v⟩)
      unfold RunOK2 at hTrap ⊢
      cases hrT : AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) v with
      | ok a t => rw [hrT] at hTrap; exact hTrap.1.1
      | error err t => rw [hrT] at hTrap; cases err <;> exact hTrap

/-! ## `AArch64_SysRegRead` / `AArch64_AutoGen_SysRegRead` dispatch -/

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

theorem pt_sysRegRead_of_autoGen {W : Footprint} {sX : IsaWitness.Std.State}
    (r : UserSysReg) (t : BitVec 5)
    (hAuto : Pt W sX (AArch64_AutoGen_SysRegRead EL0 r.op0 r.op1 r.crn r.op2 r.crm t.toNat)) :
    Pt W sX (Call.userSys (.read r t)).run := by
  refine pt_bind_ps_pt (ps_checkSystemAccess W sX _ _ _ _ _ _ _) fun _ => ?_
  refine pt_iff.2 fun u hI => ?_
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_SysRegRead r.op0.toNat r.op1.toNat r.crn.toNat r.crm.toNat r.op2.toNat t.toNat u)
  rw [sysRegRead_eq_of_user r t.toNat u]
  have hBump : ExecInvW W sX (bumpState 2896 (bumpState 2895 u)) :=
    execInvW_same (s := u) rfl rfl rfl hI
  refine pt_iff.1 (pt_bind_ps_pt (ps_x_read64 W sX t) fun _ =>
    pt_bind_ps_pt (ps_readReg Register.PSTATE) fun _ => ?_) _ hBump
  refine pt_iff.2 fun v hIv => ?_
  have hel0 : v.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff v).1 hIv.1.1.1).1.user.el0
  have hStep : Pt W sX (do
      AArch64_AutoGen_SysRegRead v.regs.PSTATE.EL r.op0 r.op1 r.crn r.op2 r.crm t.toNat
      if r == UserSysReg.dczid_el0 then dczidPostFixup t.toNat
      else do
        let b ← AArch64_CheckNVCondsIfCurrentEL r.op0.toNat r.op1.toNat r.crn.toNat r.crm.toNat r.op2.toNat
        if b then (do let w ← X_read t.toNat 64; X_set t.toNat 64 (BitVec.updateSubrange w 3 2 2#2)) else pure ()) := by
    rw [hel0]
    refine pt_bind_pt_pw hAuto fun _ => ?_
    cases hEq : (r == UserSysReg.dczid_el0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact pw_bind (pw_checkNVConds_user W sX r) fun b =>
        pw_ite _ (pw_bind (pw_x_read64 W sX t) fun _ => pw_x_set64 W sX t _) (pw_pure ())
    · simp only [↓reduceIte]
      exact pw_dczidPostFixup W sX t
  exact pt_iff.1 hStep v hIv

/-! ## Non-FP `UserSysOp.read` obligations (`nzcv`, `tpidr_el0`, `tpidrro_el0`, `dczid_el0`) -/

/-- `MRS Xt, NZCV`: reads `PSTATE.{N,Z,C,V}` into `Xt`, preserving `ExecW sX` (`Pt`). -/
theorem userSysRead_nzcv_pt (W : Footprint) (sX : IsaWitness.Std.State) (t : BitVec 5) :
    Pt W sX (Call.userSys (.read .nzcv t)).run := by
  refine pt_sysRegRead_of_autoGen .nzcv t ?_
  refine pt_iff.2 fun u hI => ?_
  have hEq := autoGenRead_nzcv EL0 t.toNat u
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 4#4 0#3 2#4 t.toNat u)
  rw [hEq]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  unfold NZCV_SysRegRead_66dd3f91dc048279
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  exact pt_iff.1 (pt_x_set64 W sX t _) u hI

/-- `MRS Xt, TPIDR_EL0`: optional EL2 FGT trap (`AArch64_SystemAccessTrap EL2 0x18`) or read into `Xt` (`Pt`). -/
theorem userSysRead_tpidr_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (t : BitVec 5) :
    Pt W sX (Call.userSys (.read .tpidr_el0 t)).run := by
  refine pt_sysRegRead_of_autoGen .tpidr_el0 t ?_
  refine pt_iff.2 fun u hI => ?_
  have hEq := autoGenRead_tpidr EL0 t.toNat u
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 13#4 2#3 0#4 t.toNat u)
  rw [hEq]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  unfold TPIDR_EL0_SysRegRead_512297cd575d98fa
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  exact pt_iff.1 (pt_fgtTrap_branch hW ha64 _ _ _
    (pt_bind_ps_pt (ps_readReg Register.TPIDR_EL0) fun _ => pt_x_set64 W sX t _)) u hI

/-- `MRS Xt, TPIDRRO_EL0`: optional EL2 FGT trap or read into `Xt` (`Pt`). -/
theorem userSysRead_tpidrro_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (t : BitVec 5) :
    Pt W sX (Call.userSys (.read .tpidrro_el0 t)).run := by
  refine pt_sysRegRead_of_autoGen .tpidrro_el0 t ?_
  refine pt_iff.2 fun u hI => ?_
  have hEq := autoGenRead_tpidrro EL0 t.toNat u
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 13#4 3#3 0#4 t.toNat u)
  rw [hEq]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  unfold TPIDRRO_EL0_SysRegRead_914a0b925fac624e
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  exact pt_iff.1 (pt_fgtTrap_branch hW ha64 _ _ _
    (pt_bind_ps_pt (ps_readReg Register.TPIDRRO_EL0) fun _ => pt_x_set64 W sX t _)) u hI

/-- `MRS Xt, DCZID_EL0`: optional EL2 FGT trap or read into `Xt` with `dczidPostFixup` (`Pt`). -/
theorem userSysRead_dczid_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (t : BitVec 5) :
    Pt W sX (Call.userSys (.read .dczid_el0 t)).run := by
  refine pt_sysRegRead_of_autoGen .dczid_el0 t ?_
  refine pt_iff.2 fun u hI => ?_
  have hEq := autoGenRead_dczid EL0 t.toNat u
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegRead EL0 3#2 3#3 0#4 7#3 0#4 t.toNat u)
  rw [hEq]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  unfold DCZID_EL0_SysRegRead_9bb2971f34b1558f
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  exact pt_iff.1 (pt_fgtTrap_branch hW ha64 _ _ _
    (pt_bind_ps_pt (ps_readReg Register.DCZID_EL0) fun _ => pt_x_set64 W sX t _)) u hI

/-! ## `AArch64_SysRegWrite` / `AArch64_AutoGen_SysRegWrite` dispatch & writable non-FP writes -/

private theorem autoGenWrite_tpidr (el : BitVec 2) (t : Int) (s : IsaWitness.Std.State) :
    AArch64_AutoGen_SysRegWrite el 3#2 3#3 13#4 2#3 0#4 t s =
      TPIDR_EL0_SysRegWrite_0cc7097850c46a2a el 3#2 3#3 13#4 2#3 0#4 t s := by
  have hs0 : AArch64_AutoGen_SysRegWrite__seg0 el 3#2 3#3 13#4 2#3 0#4 t s = .ok true s := rfl
  have hs1 : AArch64_AutoGen_SysRegWrite__seg1 el 3#2 3#3 13#4 2#3 0#4 t s = .ok true s := rfl
  have hs2 : AArch64_AutoGen_SysRegWrite__seg2 el 3#2 3#3 13#4 2#3 0#4 t s = .ok true s := rfl
  have hs3 : AArch64_AutoGen_SysRegWrite__seg3 el 3#2 3#3 13#4 2#3 0#4 t s = .ok true s := rfl
  have hs4 : AArch64_AutoGen_SysRegWrite__seg4 el 3#2 3#3 13#4 2#3 0#4 t s =
      (do TPIDR_EL0_SysRegWrite_0cc7097850c46a2a el 3#2 3#3 13#4 2#3 0#4 t; pure false) s := by
    unfold AArch64_AutoGen_SysRegWrite__seg4; rfl
  unfold AArch64_AutoGen_SysRegWrite
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, hs4, ↓reduceIte]
  cases TPIDR_EL0_SysRegWrite_0cc7097850c46a2a el 3#2 3#3 13#4 2#3 0#4 t s <;> rfl

private theorem autoGenWrite_nzcv (el : BitVec 2) (t : Int) (s : IsaWitness.Std.State) :
    AArch64_AutoGen_SysRegWrite el 3#2 3#3 4#4 0#3 2#4 t s =
      NZCV_SysRegWrite_a24ec14709a57410 el 3#2 3#3 4#4 0#3 2#4 t s := by
  have hs0 : AArch64_AutoGen_SysRegWrite__seg0 el 3#2 3#3 4#4 0#3 2#4 t s = .ok true s := rfl
  have hs1 : AArch64_AutoGen_SysRegWrite__seg1 el 3#2 3#3 4#4 0#3 2#4 t s = .ok true s := rfl
  have hs2 : AArch64_AutoGen_SysRegWrite__seg2 el 3#2 3#3 4#4 0#3 2#4 t s =
      (do NZCV_SysRegWrite_a24ec14709a57410 el 3#2 3#3 4#4 0#3 2#4 t; pure false) s := by
    unfold AArch64_AutoGen_SysRegWrite__seg2; rfl
  unfold AArch64_AutoGen_SysRegWrite
  simp only [bind, EStateM.bind, hs0, hs1, hs2, ↓reduceIte]
  cases NZCV_SysRegWrite_a24ec14709a57410 el 3#2 3#3 4#4 0#3 2#4 t s <;> rfl

private theorem skipState_same (ks : List Nat) (s : IsaWitness.Std.State) :
    (skipState ks s).regs = s.regs ∧ (skipState ks s).mem = s.mem ∧ (skipState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

private theorem sysRegWrite_eq_of_user_el0 (r : UserSysReg) (t : BitVec 5) (s : IsaWitness.Std.State)
    (hU : Debug.UserCtx s) :
    ∃ s' : IsaWitness.Std.State,
      s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags ∧
      AArch64_SysRegWrite r.op0.toNat r.op1.toNat r.crn.toNat r.crm.toNat r.op2.toNat t.toNat s =
        AArch64_AutoGen_SysRegWrite EL0 r.op0 r.op1 r.crn r.op2 r.crm t.toNat s' := by
  obtain ⟨v1, hv1⟩ := undef_pure .int trivial (nextLabel 2897 s) (bumpState 2897 s)
  simp only [Undef.run] at hv1
  have hBump1 : (bumpState 2897 s).regs = s.regs := rfl
  have hRead1 : X_read t.toNat 64 (bumpState 2897 s) =
      .ok (if t.toNat = 31 then 0#64 else s.regs.gpr[t.toNat]?.getD 0) (bumpState 2897 s) :=
    IsaWitness.Std.Regs.x_read64_total_spec t.toNat (bumpState 2897 s) t.isLt
  obtain ⟨mask, hPmu⟩ := SysTable.pmuMask_run (bumpState 2897 s) hU.el0 hU.aarch64 hU.noAArch32Above hU.aa64el0 hU.pmuCounters
  let sPmu := skipState (SysTable.pmuMaskSites (bumpState 2897 s).regs) (bumpState 2897 s)
  have ⟨hPmuRegs, hPmuMem, hPmuTags⟩ := skipState_same (SysTable.pmuMaskSites (bumpState 2897 s).regs) (bumpState 2897 s)
  obtain ⟨v2, hv2⟩ := undef_pure (.bits 64) trivial (nextLabel 2898 sPmu) (bumpState 2898 sPmu)
  obtain ⟨v3, hv3⟩ := undef_pure .bool trivial (nextLabel 2899 (bumpState 2898 sPmu)) (bumpState 2899 (bumpState 2898 sPmu))
  simp only [Undef.run, undefined_bitvector_at, undefined_bool_at, sPmu] at hv2 hv3
  let s' := bumpState 2899 (bumpState 2898 sPmu)
  have hS'Regs : s'.regs = s.regs := hPmuRegs.trans hBump1
  have hS'Mem : s'.mem = s.mem := hPmuMem
  have hS'Tags : s'.tags = s.tags := hPmuTags
  have hRead2 : X_read t.toNat 64 s' =
      .ok (if t.toNat = 31 then 0#64 else s.regs.gpr[t.toNat]?.getD 0) s' := by
    rw [IsaWitness.Std.Regs.x_read64_total_spec t.toNat s' t.isLt, hS'Regs]
  have hEl0' : s'.regs.PSTATE.EL = EL0 := by rw [hS'Regs]; exact hU.el0
  dsimp only [s', sPmu] at hRead2 hEl0'
  refine ⟨s', hS'Regs, hS'Mem, hS'Tags, ?_⟩
  have close : ∀ (op0 op1 crn crm op2 : Int) (bop0 : BitVec 2) (bop1 : BitVec 3) (bcrn : BitVec 4)
      (bop2 : BitVec 3) (bcrm : BitVec 4),
      (op0 = 3 ∧ op1 = 3 ∧ ((crn = 13 ∧ crm = 0 ∧ (op2 = 2 ∨ op2 = 3)) ∨
        (crn = 4 ∧ crm = 2 ∧ op2 = 0) ∨ (crn = 4 ∧ crm = 4 ∧ (op2 = 0 ∨ op2 = 1)) ∨
        (crn = 0 ∧ crm = 0 ∧ op2 = 7))) →
      bop0 = integer_subrange op0 1 0 → bop1 = integer_subrange op1 2 0 →
      bcrn = integer_subrange crn 3 0 → bop2 = integer_subrange op2 2 0 →
      bcrm = integer_subrange crm 3 0 →
      AArch64_SysRegWrite op0 op1 crn crm op2 t.toNat s =
        AArch64_AutoGen_SysRegWrite EL0 bop0 bop1 bcrn bop2 bcrm t.toNat s' := by
    rintro op0 op1 crn crm op2 bop0 bop1 bcrn bop2 bcrm hcases rfl rfl rfl rfl rfl
    rcases hcases with ⟨rfl, rfl, ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    all_goals
      unfold AArch64_SysRegWrite
      simp only [Int.reduceBEq, Int.reduceSub, Int.reduceAdd,
        show (Sail.BitVec.castWidth (m := 3) (integer_subrange 0 3 1)) = 0#3 from rfl,
        BitVec.reduceBEq, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      simp only [sailME_bind_if, sailME_run_bind_lift,
        bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
      simp only [sailME_run_if, sailME_run_bind_lift, sailME_run_pure, sailM_bind_pure_unit]
      simp only [bind, EStateM.bind, occLabel_run, undefined_int_at, hv1, hRead1, hPmu,
        undefined_bitvector_at, undefined_bool_at, hv2, hv3, hRead2,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, PreSail.readReg_apply, Register.PSTATE, hEl0']
      rfl
  cases r
  · exact close 3 3 13 0 2 3#2 3#3 13#4 2#3 0#4 (by decide) rfl rfl rfl rfl rfl
  · exact close 3 3 13 0 3 3#2 3#3 13#4 3#3 0#4 (by decide) rfl rfl rfl rfl rfl
  · exact close 3 3 4 2 0 3#2 3#3 4#4 0#3 2#4 (by decide) rfl rfl rfl rfl rfl
  · exact close 3 3 4 4 0 3#2 3#3 4#4 0#3 4#4 (by decide) rfl rfl rfl rfl rfl
  · exact close 3 3 4 4 1 3#2 3#3 4#4 1#3 4#4 (by decide) rfl rfl rfl rfl rfl
  · exact close 3 3 0 0 7 3#2 3#3 0#4 7#3 0#4 (by decide) rfl rfl rfl rfl rfl

theorem pt_sysRegWrite_of_autoGen {W : Footprint} {sX : IsaWitness.Std.State}
    (r : UserSysReg) (t : BitVec 5)
    (hAuto : Pt W sX (AArch64_AutoGen_SysRegWrite EL0 r.op0 r.op1 r.crn r.op2 r.crm t.toNat)) :
    Pt W sX (Call.userSys (.write r t)).run := by
  refine pt_bind_ps_pt (ps_checkSystemAccess W sX _ _ _ _ _ _ _) fun _ => ?_
  refine pt_iff.2 fun u hI => ?_
  have hU := ((cycleExecReady_iff u).1 hI.1.1.1).1.user
  obtain ⟨u', hr, hm, ht, hEq⟩ := sysRegWrite_eq_of_user_el0 r t u hU
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_SysRegWrite r.op0.toNat r.op1.toNat r.crn.toNat r.crm.toNat r.op2.toNat t.toNat u)
  rw [hEq]
  exact pt_iff.1 hAuto u' (execInvW_same hr hm ht hI)

private theorem frames_tpidr_el0 (v : BitVec 64) :
    Footprint.Frames [.bBitVec_64 .TPIDR_EL0] (Register.TPIDR_EL0.set v) := by
  intro r
  cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.TPIDR_EL0, Regs.ref_BitVec_64]
  congr 1
  funext k
  by_cases hk : k = .TPIDR_EL0
  · subst hk; simp only [RegMap.set, ↓reduceIte]
  · simp only [RegMap.set, hk, ↓reduceIte]

private theorem frames_nzcv (n z c v : BitVec 1) :
    Footprint.Frames [.nzcv]
      (fun r => { r with PSTATE := { r.PSTATE with N := n, Z := z, C := c, V := v } }) := by
  intro r
  cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]

/-- `MSR NZCV, Xt`: writes `PSTATE.{N,Z,C,V}` from `Xt[31:28]`, preserving `ExecW sX` (`Pt`). -/
theorem userSysWrite_nzcv_pt (W : Footprint) (sX : IsaWitness.Std.State) (t : BitVec 5) :
    Pt W sX (Call.userSys (.write .nzcv t)).run := by
  refine pt_sysRegWrite_of_autoGen .nzcv t ?_
  refine pt_iff.2 fun u hI => ?_
  have hEq := autoGenWrite_nzcv EL0 t.toNat u
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 4#4 0#3 2#4 t.toNat u)
  rw [hEq]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  unfold NZCV_SysRegWrite_a24ec14709a57410
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE]
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    ((if u.regs.PSTATE.EL == EL0 then (_ : SailM Unit) else (_ : SailM Unit)) u)
  rw [hel0]
  simp only [EL0, beq_self_eq_true, ↓reduceIte, EStateM.bind,
    IsaWitness.Std.Regs.x_read64_total_spec t.toNat u t.isLt,
    PreSail.readReg_apply, PreSail.writeReg_apply]
  exact execW_of_frames .nzcv _ (frames_nzcv _ _ _ _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hI.1.1

/-- `MSR TPIDR_EL0, Xt`: optional EL2 FGT trap (`AArch64_SystemAccessTrap EL2 0x18`) or write `TPIDR_EL0` (`Pt`). -/
theorem userSysWrite_tpidr_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (t : BitVec 5) :
    Pt W sX (Call.userSys (.write .tpidr_el0 t)).run := by
  refine pt_sysRegWrite_of_autoGen .tpidr_el0 t ?_
  refine pt_iff.2 fun u hI => ?_
  have hEq := autoGenWrite_tpidr EL0 t.toNat u
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 13#4 2#3 0#4 t.toNat u)
  rw [hEq]
  have hel0 : u.regs.PSTATE.EL = EL0 := ((cycleExecReady_iff u).1 hI.1.1.1).1.user.el0
  unfold TPIDR_EL0_SysRegWrite_0cc7097850c46a2a
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE,
    hel0, beq_self_eq_true, ↓reduceIte]
  exact pt_iff.1 (pt_fgtTrap_branch hW ha64 _ _ _
    (pt_bind_ps_pt (ps_x_read64 W sX t) fun v =>
      pt_iff.2 fun w hIw => by
        simp only [PreSail.writeReg_apply]
        exact execW_of_frames (.bBitVec_64 .TPIDR_EL0) (Register.TPIDR_EL0.set v) (frames_tpidr_el0 v)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hIw.1.1)) u hI

/-! ## Non-vacuous witness -/

/-- Non-vacuous witness exercising `userSysRead_nzcv_pt` and `userSysWrite_tpidr_pt` on `execInv_pilot`. -/
theorem s3_userSysReg_sat :
    ∃ sX : IsaWitness.Std.State,
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX)
        ((Call.userSys (.read .nzcv 0#5)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX)
        ((Call.userSys (.write .tpidr_el0 0#5)).run sX) := by
  obtain ⟨sX, hExec⟩ := execInv_pilot
  have ha64 : sX.regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  have hW : WriteFpOK [.bInt .SEE] := writeFpOK_of_strict fun el hel => by
    unfold Exception.Disj
    change (Exception.entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
      (Exception.Iesb.entrySub.spe ++ [.bInt .SEE]))).Pairwise _ ∧ _
    rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hStart : ExecInvW [.bInt .SEE] sX sX := ⟨hExec, Exception.restore_self [.bInt .SEE] sX.regs⟩
  exact ⟨sX,
    pt_iff.1 (userSysRead_nzcv_pt _ sX 0#5) sX hStart,
    pt_iff.1 (userSysWrite_tpidr_pt hW ha64 0#5) sX hStart⟩


end

end IsaWitness.Std.Cycle.Proof
