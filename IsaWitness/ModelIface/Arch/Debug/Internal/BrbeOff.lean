/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame

/-! `Debug.Off.brbeOff` from the BRBCR EL0 enables alone (no `MDCR_EL3.SBRBE` premise). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Debug

namespace IsaWitness.Std.Debug
set_option autoImplicit false


private theorem elUsing_noAA32_run' (s : State) (el : BitVec 2)
    (h32 : haveAArch32EL s.regs el = false) :
    ELUsingAArch32 el s =
      .ok false (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)) := by
  have hr := isSecureBelowEL3_regs s
  unfold ELUsingAArch32 ELStateUsingAArch32
  simp [bind, EStateM.bind, isSecureBelowEL3_run, occLabel_run, PreSail.undefined_bool_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    elK_run, elK, bump_regs, hr, h32, ArmFull.assert, PreSail.assert]

private theorem currentSec_run (s : State) (h0 : s.regs.PSTATE.EL = EL0)
    (ha : noAArch32Above s.regs) (hv : SecurityEncodingValid s.regs) :
    CurrentSecurityState () s = .ok (Mem.security0 s.regs) (skipState (Mem.security0Sites s.regs) s)
        := by
  unfold CurrentSecurityState
  simp only [bind, EStateM.bind, PreSail.readReg_apply]
  exact Mem.securityStateAtEL_run' _ h0 s ha hv

private theorem frameSkip' (ks : List Nat) (s : State) : Translate.Proof.Frame s (skipState ks s) :=
    by
  induction ks generalizing s with
  | nil => exact Translate.Proof.Frame.refl s
  | cons k ks ih => exact (Translate.Proof.frame_bump k s).trans (ih _)

set_option hygiene false in
local macro "brbe_fin" h:term:max : tactic =>
    `(tactic| exact ⟨_, rfl, ($h).1, ($h).2.1, trivial, ($h).2.2.1⟩)

set_option hygiene false in
local macro "brbe_tail" w:term:max hw:term:max hF:term:max : tactic => `(tactic| (
  have hr := (el2Enabled_regs $w).trans $hw
  have hFe := ($hF).trans (Translate.Proof.el2Enabled_frame $w)
  by_cases he : (el2Enabled $w).fst = true <;>
  by_cases hg : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
  simp only [he, hg, hr, he1s, he2s, ite_true, ite_false, Bool.false_eq_true] <;>
  brbe_fin hFe))

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

-- CORE: Every MDCR_EL3.SBRBE value either prohibits recording or defers to the BRBCR enables, which
-- are zero.
/-- At EL0, branch recording is not allowed when the EL0 enables `BRBCR_EL1.E0BRE` and
`BRBCR_EL2.E0HBRE` are clear,
whatever `MDCR_EL3.SBRBE`, `BRBFCR_EL1.PAUSED`, `HCR_EL2.TGE` and the security state are. -/
theorem branchRecordAllowed_el0_brbcr (s : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : featureAt s.regs .FEAT_AA32EL0 = false) (ha : noAArch32Above s.regs)
    (hv : SecurityEncodingValid s.regs)
    (he1 : _get_BRBCR_EL1_Type_E0BRE (Register.BRBCR_EL1.get s.regs) = 0#1)
    (he2 : _get_BRBCR_EL2_Type_E0HBRE (Register.BRBCR_EL2.get s.regs) = 0#1) :
    Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false := by
  intro t same
  rw [h0]
  have hrt : t.regs = s.regs := same.1
  let u := bumpState 488 (bumpState 487 (isSecureBelowEL3 t).2)
  have hur : u.regs = s.regs := (isSecureBelowEL3_regs t).trans hrt
  have hrun : ELUsingAArch32 EL0 t = .ok false u :=
    elUsing_noAA32_run' t EL0 (by simpa [haveAArch32EL, hrt] using h32)
  have hne : (EL0 == EL3) = false := by decide
  have h0u : u.regs.PSTATE.EL = EL0 := hur ▸ h0
  have hau : noAArch32Above u.regs := hur ▸ ha
  have hvu : SecurityEncodingValid u.regs := hur ▸ hv
  have hsec := currentSec_run u h0u hau hvu
  have he1' : _get_BRBCR_EL1_Type_E0BRE (u.regs.bank_BitVec_64 .BRBCR_EL1) = 0#1 := hur ▸ he1
  have he2' : _get_BRBCR_EL2_Type_E0HBRE (u.regs.bank_BitVec_64 .BRBCR_EL2) = 0#1 := hur ▸ he2
  have hFu : Translate.Proof.Frame t u :=
    (Translate.Proof.isSecureBelowEL3_frame t).trans
      ((Translate.Proof.frame_bump _ _).trans (Translate.Proof.frame_bump _ _))
  let v := skipState (Mem.security0Sites u.regs) u
  have hFv : Translate.Proof.Frame t v := hFu.trans (frameSkip' _ _)
  have hFeu : Translate.Proof.Frame t (el2Enabled u).2 := hFu.trans
      (Translate.Proof.el2Enabled_frame u)
  have hFev : Translate.Proof.Frame t (el2Enabled v).2 := hFv.trans
      (Translate.Proof.el2Enabled_frame v)
  have hvr : v.regs = s.regs := (skipState_regs _ _).trans hur
  have heur : (el2Enabled u).2.regs = s.regs := (el2Enabled_regs u).trans hur
  have hevr : (el2Enabled v).2.regs = s.regs := (el2Enabled_regs v).trans hvr
  have he1s : (_get_BRBCR_EL1_Type_E0BRE (Register.BRBCR_EL1.get s.regs) == 1#1) = false := by
    rw [he1]; decide
  have he2s : (_get_BRBCR_EL2_Type_E0HBRE (Register.BRBCR_EL2.get s.regs) == 1#1) = false := by
    rw [he2]; decide
  unfold Exception.Drive.Keeps BranchRecordAllowed
  simp only [bind, EStateM.bind, hrun, PreSail.readReg_apply, haveEL_run, hne, pure, EStateM.pure,
    sail_ite_apply, hsec, el2Enabled_run, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    show (EL0 == EL2) = false by decide, show (EL0 == EL1) = false by decide]
  by_cases hp : (_get_BRBFCR_EL1_Type_PAUSED (Register.BRBFCR_EL1.get u.regs) == 1#1) = true
  · simp only [hp, ite_true]; brbe_fin hFu
  simp only [hp, ite_false, Bool.false_eq_true]
  by_cases h3 : haveEL u.regs EL3 = true
  · simp only [h3, ite_true]
    by_cases hz : (_get_MDCR_EL3_Type_SBRBE (Register.MDCR_EL3.get u.regs) == 0#2) = true
    · simp only [hz, ite_true]; brbe_fin hFu
    simp only [hz, ite_false, Bool.false_eq_true]
    by_cases hS : (Mem.security0 u.regs == SecurityState.SS_Secure) = true
    · simp only [hS, ite_true]
      by_cases ho : (_get_MDCR_EL3_Type_SBRBE (Register.MDCR_EL3.get (skipState (Mem.security0Sites
          u.regs) u).regs) == 1#2) = true
      · simp only [ho, ite_true]; brbe_fin hFv
      simp only [ho, ite_false, Bool.false_eq_true]
      brbe_tail (skipState (Mem.security0Sites u.regs) u) hvr hFv
    simp only [hS, ite_false, Bool.false_eq_true]
    brbe_tail (skipState (Mem.security0Sites u.regs) u) hvr hFv
  simp only [h3, ite_false, Bool.false_eq_true]
  brbe_tail u hur hFu

end

end IsaWitness.Std.Debug
