/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.HintErrorCalls
public import IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.Proof.SysAccessProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run

/-!
# Terminal error obligation for system-register bodies (burn-5, pipeline A40 system ErrorCalls)

`Tok r m`: from any `ExecW r` state with the projection of `r`, a run of `m` returns in `ExecW r`, fails untaken
with the projection of `r`, or takes an exception meeting `TakenRegs r`. `tok_fgtTrap_branch`: the EL2
fine-grained-trap gate of the EL0 register rows (`AArch64_SystemAccessTrap EL2 0x18`) keeps `Tok`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The terminal error obligation of a register body, from a projected execution state. -/
@[expose] def Tok (r : State) {α : Type} (m : SailM α) : Prop :=
  ∀ v, ExecW r v → projRegs v = projRegs r →
    RunOK2 (ExecW r) (fun t => projRegs t = projRegs r) (TakenRegs r) (m v)

theorem tok_same {r v w : State} {α : Type} {m : SailM α} (h : Tok r m) (hv : ExecW r v)
    (hp : projRegs v = projRegs r) (hr : w.regs = v.regs) (hm : w.mem = v.mem) (ht : w.tags = v.tags) :
    RunOK2 (ExecW r) (fun t => projRegs t = projRegs r) (TakenRegs r) (m w) :=
  h w (execW_same hr hm ht hv) ((projRegs_congr hr).trans hp)

/-- The EL2 system-access trap with class 0x18 at an EL2-enabled state. -/
theorem tok_sysTrapEL2 {r v : State} (hv : ExecW r v) (hp : projRegs v = projRegs r)
    (hel2 : (Regime.el2Enabled v).1 = true) :
    RunOK2 (ExecW r) (fun t => projRegs t = projRegs r) (TakenRegs r)
      (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) v) :=
  sysAccess_runOK2 hv hp (Or.inr ⟨rfl, hel2⟩) (Or.inr (Or.inr rfl))

theorem bumpsState_same' (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs ∧ (BtiStep.bumpsState ks s).mem = s.mem ∧
      (BtiStep.bumpsState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih => exact ih _

theorem tok_fgtTrap_branch {r : State} (fgtEn bit : BitVec 1) (k : SailM Unit) (hk : Tok r k) :
    Tok r (do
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
  intro u hu hpu
  have hU := ((cycleExecReady_iff u).1 hu.1).1.user
  have hSites := SimdAccess.el2EnabledSites u hU.noAArch32Above hU.aa64el0
  have ⟨hr, hm, ht⟩ := bumpsState_same' (SimdAccess.el2Sites u.regs) u
  let v := BtiStep.bumpsState (SimdAccess.el2Sites u.regs) u
  have hv : ExecW r v := execW_same hr hm ht hu
  have hpv : projRegs v = projRegs r := (projRegs_congr hr).trans hpu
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
    exact hk v hv hpv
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
      exact hk v hv hpv
    · simp only [↓reduceIte]
      exact tok_sysTrapEL2 hv hpv hel2v

end
end IsaWitness.Std.Cycle.Proof
