/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Base.Interface.EndOfDecode
import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.P.Model.Run

public noncomputable section

/-!
# The end-of-decode check (BTI)

Every A64 decode ends with `__ArmCertEndOfDecode`: without FEAT_BTI it does nothing (`eod_off`);
with FEAT_BTI, in
AArch64, it is the branch-target check (`eod_on_btc`), which takes the branch-target exception
exactly when
`btiFault` holds (`btc_run`, `bteAt_run`). `bind_ok` peels one bind of a known run; proofs inside
large model
bodies use it, never `simp` over the whole body.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
namespace IsaWitness.Std

theorem sail_ite_apply {α : Type} (c : Prop) [Decidable c] (a b : SailM α) (s : State) :
    (if c then a else b) s = if c then a s else b s := by
  split <;> rfl

theorem feature_run (f : Feature) (s : State) : IsFeatureImplemented f s = .ok (featureAt s.regs f)
    s := by
  simp [IsFeatureImplemented, featureAt, bind, EStateM.bind, PreSail.readReg_apply, pure,
      EStateM.pure]

theorem eod_off (s : State) (h : featureAt s.regs .FEAT_BTI = false) : __ArmCertEndOfDecode () s =
    .ok () s := by
  simp [__ArmCertEndOfDecode, HaveBTIExt, feature_run, h, bind, EStateM.bind, pure, EStateM.pure]

theorem usingAArch32_run (s : State) (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs
    .FEAT_AA64EL0 = true) :
    UsingAArch32 () s = .ok false s := by
  simp [UsingAArch32, HaveAArch32, HaveAArch64, feature_run, aa64, nrw, bind, EStateM.bind, pure,
      EStateM.pure, PreSail.readReg_apply, ArmFull.assert, PreSail.assert]
  split <;> simp_all [feature_run, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
      ArmFull.assert, PreSail.assert]

theorem halted_run (s : State) : Halted () s = .ok (haltedAt s.regs) s := by
  by_cases hc : _get_EDSCR_Type_STATUS (BitVec.updateSubrange (s.regs.bank_BitVec_32
      Bank_BitVec_32._EDSCR) 30 29
      (BitVec.slice (s.regs.bank_BitVec_64 Bank_BitVec_64.MDCCSR_EL0) 29 2)) = 1#6 <;>
  simp [Halted, EDSCR_read, haltedAt, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
      hc,
    sail_ite_apply]

theorem pstate_get (r : Regs) : Register.PSTATE.get r = r.PSTATE := rfl
theorem btc_get (r : Regs) : Register.BTypeCompatible.get r = r.BTypeCompatible := rfl
theorem igp_get (r : Regs) : Register.InGuardedPage.get r = r.bank_Bool .InGuardedPage := rfl
theorem pc_get (r : Regs) : Register._PC.get r = r._PC := rfl

theorem thisInstrAddr_run (s : State) : ThisInstrAddr 64 s = .ok s.regs._PC s := by
  simp only [ThisInstrAddr, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, pc_get]
  simp (config := {decide := true}) [BitVec.castWidth, Sail.BitVec.extractLsb, Int.toNatChecked,
    Sail.Int.toNatChecked, EStateM.pure, ArmFull.assert, PreSail.assert]
  show EStateM.Result.ok (BitVec.extractLsb 63 0 s.regs._PC) s = _
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb]
  omega

theorem eod_on_btc (s : State) (h : featureAt s.regs .FEAT_BTI = true) (nrw : s.regs.PSTATE.nRW =
    0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) : __ArmCertEndOfDecode () s = BranchTargetCheck
        () s := by
  simp [__ArmCertEndOfDecode, HaveBTIExt, feature_run, h, usingAArch32_run s nrw aa64, bind,
      EStateM.bind, pure,
    EStateM.pure]

theorem bind_ok {α β : Type} {x : SailM α} {k : α → SailM β} {s : State} {a : α} (hx : x s = .ok a
    s) :
    (x >>= k) s = k a s := by
  show EStateM.bind x k s = _
  simp only [EStateM.bind, hx]

theorem btc_run (s : State) (h : featureAt s.regs .FEAT_BTI = true) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    BranchTargetCheck () s = if btiFault s then bteAt s else .ok () s := by
  unfold BranchTargetCheck
  refine (bind_ok (a := true) ?_).trans ?_
  · simp [HaveBTIExt, feature_run, h, usingAArch32_run s nrw aa64, bind, EStateM.bind, pure,
      EStateM.pure]
  refine (bind_ok (a := ()) ?_).trans ?_
  · simp [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
  refine (bind_ok (a := btiFault s) ?_).trans ?_
  · cases g : s.regs.bank_Bool .InGuardedPage <;> cases bt : (s.regs.PSTATE.BTYPE != 0#2) <;>
      cases bc : s.regs.BTypeCompatible <;> cases hl : haltedAt s.regs <;>
      simp [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, halted_run, pstate_get,
          btc_get,
        btiFault, igp_get, g, bt, bc, hl, sail_ite_apply]
  · cases btiFault s <;> rfl

theorem bteAt_run (s : State) : bteAt s = AArch64_BranchTargetException (pcBits s) s := by
  show (ThisInstrAddr 64 >>= fun pc =>
      AArch64_BranchTargetException (Sail.BitVec.extractLsb pc 51 0)) s = _
  exact bind_ok (k := fun pc => AArch64_BranchTargetException (Sail.BitVec.extractLsb pc 51 0))
      (thisInstrAddr_run s)


end IsaWitness.Std
