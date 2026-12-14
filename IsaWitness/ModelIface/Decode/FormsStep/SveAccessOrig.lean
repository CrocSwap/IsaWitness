/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveAccessBase

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess
open IsaWitness.Std.VectorEnable

namespace IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

section
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]

private theorem undef_bool_at_ok (site : Nat) (s : State) :
    ∃ b : Bool, (do (undefined_bool_at (← PreSail.occLabel site) ()) : SailM Bool) s =
      .ok b (bumpState site s) := by
  simp only [Bind.bind, EStateM.bind, hRun.occLabel_run, undefined_bool_at,
    PreSail.internal_pick_at, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  exact ⟨_, rfl⟩

private theorem origEL3_run (next : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ((do
        let w__37 ← HaveEL EL3
        if w__37 then
          (do
            let w__38 ← readReg Register.CPTR_EL3
            if _get_CPTR_EL3_Type_EZ w__38 == 0#1 then
              (do
                (do
                  let w__39 ← EL3SDDUndef ()
                  if w__39 then sailThrow (exception.Error_Undefined ())
                  else SVEAccessTrap EL3)
                let w__40 ← readReg Register.CPTR_EL3
                if _get_CPTR_EL3_Type_TFP w__40 == 1#1 then
                  (do
                    let w__41 ← EL3SDDUndef ()
                    if w__41 then sailThrow (exception.Error_Undefined ())
                    else AArch64_AdvSIMDFPAccessTrap EL3)
                else pure ())
            else
              (do
                let w__40 ← readReg Register.CPTR_EL3
                if _get_CPTR_EL3_Type_TFP w__40 == 1#1 then
                  (do
                    let w__41 ← EL3SDDUndef ()
                    if w__41 then sailThrow (exception.Error_Undefined ())
                    else AArch64_AdvSIMDFPAccessTrap EL3)
                else pure ()))
        else pure ()) >>= fun _ => next.run) s =
      (checkVectorEL3 false next).run s := by
  have h3eq := hSimd.haveEL3_eq s.regs cfg.noAArch32Above
  cases h3 : hasEL3 s.regs
  · simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3eq, h3, pure_apply_u,
      checkVectorEL3, vectorTrap, checkEL3, testRegs, prog_test_run,
      VectorEnable.el3Blocked, el3TrapEnabled, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  · cases hEz : (_get_CPTR_EL3_Type_EZ (Register.CPTR_EL3.get s.regs) == 0#1)
    · cases hTfp : (_get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get s.regs) == 1#1)
      · simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3eq, h3, PreSail.readReg_apply,
          hEz, hTfp, pure_apply_u, checkVectorEL3, vectorTrap, checkEL3, testRegs, prog_test_run,
          VectorEnable.el3Blocked, el3TrapEnabled, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
      · simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3eq, h3, PreSail.readReg_apply,
          hEz, hTfp, pure_apply_u, hSimd.el3TrapUndefined_run, checkVectorEL3, vectorTrap,
          checkEL3, testRegs, prog_test_run, VectorEnable.el3Blocked, el3TrapEnabled,
          Bool.false_eq_true, Bool.true_and, ↓reduceIte]
        cases el3TrapUndefined s.regs
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨e, t, hErr⟩ := ae_fpTrap_u EL3 s
          rw [hErr, hSimd.fpTrap_result, hErr]
        · simp only [↓reduceIte]; rfl
    · simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3eq, h3, PreSail.readReg_apply,
        hEz, pure_apply_u, hSimd.el3TrapUndefined_run, checkVectorEL3, vectorTrap, checkEL3,
        testRegs, prog_test_run, VectorEnable.el3Blocked, el3TrapEnabled,
        Bool.false_eq_true, Bool.true_and, ↓reduceIte]
      cases el3TrapUndefined s.regs
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hAv3 : haveEL s.regs EL3 = true := h3eq.trans h3
        rw [sveTrap_run EL3 s cfg hAv3 (by decide)]
        obtain ⟨e, t, hErr⟩ := ae_sveTrap_u EL3 s
        rw [hErr]
      · simp only [↓reduceIte]; rfl

private theorem origEL2_body_run (next : Prog) (k : SailM Unit) (s1 : State)
    (cfg1 : ReadyBtiStep.ExecutionConfig s1.regs) (hHas2 : hasEL2 s1.regs = true)
    (hk : k s1 = (checkVectorEL3 false next).run s1) :
    ((do
        let w__26 ← ((do
          if (← HaveVirtHostExt ()) then
            (do
              let w__25 ← readReg Register.HCR_EL2
              pure (_get_HCR_EL2_Type_E2H w__25 == 1#1))
          else pure false) : SailM Bool)
        if w__26 then
          (do
            let w__27 ← readReg Register.CPTR_EL2
            let b__2 := _get_CPTR_EL2_Type_ZEN w__27
            let disabled ← ((do
              if ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__2 0 0)) ==
                  (0#1 : BitVec 1)) then pure true
              else
                match b__2 with
                | 0b01 =>
                  if (← do let w__28 ← readReg Register.PSTATE; pure (w__28.EL == EL0)) then
                    (do let w__29 ← readReg Register.HCR_EL2
                        pure (_get_HCR_EL2_Type_TGE w__29 == 1#1))
                  else pure false
                | _ => pure false) : SailM Bool)
            if disabled then
              (do
                SVEAccessTrap EL2
                let w__31 ← readReg Register.CPTR_EL2
                let b__3 := _get_CPTR_EL2_Type_FPEN w__31
                let disabled ← ((do
                  if ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__3 0 0)) ==
                      (0#1 : BitVec 1)) then pure true
                  else
                    match b__3 with
                    | 0b01 =>
                      if (← do let w__32 ← readReg Register.PSTATE; pure (w__32.EL == EL0)) then
                        (do let w__33 ← readReg Register.HCR_EL2
                            pure (_get_HCR_EL2_Type_TGE w__33 == 1#1))
                      else pure false
                    | _ => pure false) : SailM Bool)
                if disabled then AArch64_AdvSIMDFPAccessTrap EL2 else pure ())
            else
              (do
                let w__31 ← readReg Register.CPTR_EL2
                let b__3 := _get_CPTR_EL2_Type_FPEN w__31
                let disabled ← ((do
                  if ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__3 0 0)) ==
                      (0#1 : BitVec 1)) then pure true
                  else
                    match b__3 with
                    | 0b01 =>
                      if (← do let w__32 ← readReg Register.PSTATE; pure (w__32.EL == EL0)) then
                        (do let w__33 ← readReg Register.HCR_EL2
                            pure (_get_HCR_EL2_Type_TGE w__33 == 1#1))
                      else pure false
                    | _ => pure false) : SailM Bool)
                if disabled then AArch64_AdvSIMDFPAccessTrap EL2 else pure ()))
        else
          (do
            let w__35 ← readReg Register.CPTR_EL2
            if _get_CPTR_EL2_Type_TZ w__35 == 1#1 then
              (do
                SVEAccessTrap EL2
                let w__36 ← readReg Register.CPTR_EL2
                if _get_CPTR_EL2_Type_TFP w__36 == 1#1 then AArch64_AdvSIMDFPAccessTrap EL2
                else pure ())
            else
              (do
                let w__36 ← readReg Register.CPTR_EL2
                if _get_CPTR_EL2_Type_TFP w__36 == 1#1 then AArch64_AdvSIMDFPAccessTrap EL2
                else pure ()))) >>= fun _ => k) s1 =
      (testRegs (VectorEnable.el2Blocked false) (vectorTrap false EL2)
        (testRegs el2TrapUsesFpen
          (testRegs el2TrapFpenDisabled (fpTrap EL2) (checkVectorEL3 false next))
          (testRegs el2TrapTfp (fpTrap EL2) (checkVectorEL3 false next)))).run s1 := by
  have h2eq := hSimd.haveEL2_eq s1.regs cfg1.noAArch32Above
  have hAv2 : haveEL s1.regs EL2 = true := h2eq.trans hHas2
  have hW26 : ((do
      if (← HaveVirtHostExt ()) then
        (do let w__25 ← readReg Register.HCR_EL2
            pure (_get_HCR_EL2_Type_E2H w__25 == 1#1))
      else pure false) : SailM Bool) s1 =
      .ok (el2TrapUsesFpen s1.regs) s1 := by
    unfold HaveVirtHostExt el2TrapUsesFpen
    rcases bool_cases_u (featureAt s1.regs .FEAT_VHE) with hVhe | hVhe <;>
      simp only [Bind.bind, EStateM.bind, hEnd.feature_run, hVhe, Bool.false_eq_true,
        Bool.false_and, Bool.true_and, ↓reduceIte, PreSail.readReg_apply, pure_apply_u]
  rw [bind_assoc_u, bind_ok_u hW26]
  simp only [vectorTrap, testRegs, prog_test_run, VectorEnable.el2Blocked, el2TrapFpenDisabled,
    el2TrapTfp, show (featureAt s1.regs .FEAT_VHE &&
      (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s1.regs) == 1#1)) =
      el2TrapUsesFpen s1.regs from rfl]
  rcases bool_cases_u (el2TrapUsesFpen s1.regs) with hUses | hUses
  · simp only [hUses, Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.CPTR_EL2 s1)]
    rcases bool_cases_u (_get_CPTR_EL2_Type_TZ (Register.CPTR_EL2.get s1.regs) == 1#1)
      with hTz | hTz
    · simp only [hTz, Bool.false_eq_true, ↓reduceIte]
      rw [bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.CPTR_EL2 s1)]
      rcases bool_cases_u (_get_CPTR_EL2_Type_TFP (Register.CPTR_EL2.get s1.regs) == 1#1)
        with hTfp | hTfp
      · simp only [hTfp, Bool.false_eq_true, ↓reduceIte, bind_ok_u (pure_apply_u () s1)]
        exact hk
      · simp only [hTfp, ↓reduceIte]
        obtain ⟨e, t, hErr⟩ := ae_fpTrap_u EL2 s1
        rw [bind_err_u hErr, hSimd.fpTrap_result, hErr]
    · simp only [hTz, ↓reduceIte]
      obtain ⟨e, t, hErr⟩ := ae_sveTrap_u EL2 s1
      rw [bind_assoc_u, bind_err_u ((sveTrap_run EL2 s1 cfg1 hAv2 (by decide)).trans hErr), hErr]
  · simp only [hUses, Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.CPTR_EL2 s1), bind_assoc_u]
    refine bind_eq_of_ok (el2Bits_eq _ s1 cfg1.el0) ?_
    rcases bool_cases_u ((Sail.BitVec.extractLsb
        (_get_CPTR_EL2_Type_ZEN (Register.CPTR_EL2.get s1.regs)) 0 0 == 0#1) ||
        (_get_CPTR_EL2_Type_ZEN (Register.CPTR_EL2.get s1.regs) == 1#2 &&
        _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s1.regs) == 1#1)) with hZen | hZen
    · simp only [hZen, Bool.false_eq_true, ↓reduceIte]
      rw [bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.CPTR_EL2 s1), bind_assoc_u]
      refine bind_eq_of_ok (el2Bits_eq _ s1 cfg1.el0) ?_
      rcases bool_cases_u ((Sail.BitVec.extractLsb
          (_get_CPTR_EL2_Type_FPEN (Register.CPTR_EL2.get s1.regs)) 0 0 == 0#1) ||
          (_get_CPTR_EL2_Type_FPEN (Register.CPTR_EL2.get s1.regs) == 1#2 &&
          _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s1.regs) == 1#1)) with hFpen | hFpen
      · simp only [hFpen, Bool.false_eq_true, ↓reduceIte, bind_ok_u (pure_apply_u () s1)]
        exact hk
      · simp only [hFpen, ↓reduceIte]
        obtain ⟨e, t, hErr⟩ := ae_fpTrap_u EL2 s1
        rw [bind_err_u hErr, hSimd.fpTrap_result, hErr]
    · simp only [hZen, ↓reduceIte]
      obtain ⟨e, t, hErr⟩ := ae_sveTrap_u EL2 s1
      rw [bind_assoc_u, bind_err_u ((sveTrap_run EL2 s1 cfg1 hAv2 (by decide)).trans hErr), hErr]

theorem checkOriginalSVE_run (next : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (sve : featureAt s.regs .FEAT_SVE = true) :
    (CheckOriginalSVEEnabled () >>= fun _ => next.run) s =
      (checkVectorMode false next).run s := by
  let s0 := bumpState 1710 s
  have hr0 : s0.regs = s.regs := rfl
  have cfg0 : ReadyBtiStep.ExecutionConfig s0.regs := cfg
  have hHost := hSimd.isInHost_run s0 cfg0.el0 cfg0.noAArch32Above cfg0.aa64el0
  have hr1 : (BtiStep.bumpsState (hostSites s0.regs) s0).regs = s.regs :=
    (hBti.bumpsState_regs _ _).trans hr0
  obtain ⟨b0, hb0⟩ := undef_bool_at_ok 1710 s
  have hPrio : ((do
      if (← do
        if (← HaveEL EL3) then
          (do
            if (← do let w__2 ← readReg Register.CPTR_EL3; pure (_get_CPTR_EL3_Type_EZ w__2 == 0#1))
            then pure true
            else do let w__3 ← readReg Register.CPTR_EL3; pure (_get_CPTR_EL3_Type_TFP w__3 == 1#1))
        else pure false) then EL3SDDUndefPriority () else pure false) : SailM Bool) s0 =
      .ok false s0 := by
    rcases bool_cases_u (haveEL s0.regs EL3) with h3 | h3
    · simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3, Bool.false_eq_true, ↓reduceIte,
        pure_apply_u]
    · rcases bool_cases_u
          (_get_CPTR_EL3_Type_EZ (Register.CPTR_EL3.get s0.regs) == 0#1) with hEz | hEz
      · rcases bool_cases_u
            (_get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get s0.regs) == 1#1) with hTfp | hTfp <;>
          simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3, PreSail.readReg_apply, hEz, hTfp,
            Bool.false_eq_true, ↓reduceIte, pure_apply_u, hSimd.el3Priority_run]
      · simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3, PreSail.readReg_apply, hEz,
          Bool.false_eq_true, ↓reduceIte, pure_apply_u, hSimd.el3Priority_run]
  have hW12 : ((do
      if (← do
        if (← do let w__8 ← readReg Register.PSTATE; pure (w__8.EL == EL0)) then pure true
        else do let w__9 ← readReg Register.PSTATE; pure (w__9.EL == EL1))
      then (do let w__11 ← IsInHost (); pure (!w__11))
      else pure false) : SailM Bool) s0 =
      .ok (!hostAt s0.regs) (BtiStep.bumpsState (hostSites s0.regs) s0) := by
    simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, cfg0.el0, EL0,
      beq_self_eq_true, pure_apply_u, ↓reduceIte, hHost]
  have hStep23 : ∀ (m2 m3 : SailM Unit) (t : State),
      (m2 >>= fun _ => m3 >>= fun _ => next.run) t = (checkVectorEL2 false next).run t →
      ((m2 >>= fun _ => m3) >>= fun _ => next.run) t = (checkVectorEL2 false next).run t := by
    intro m2 m3 t h
    exact (bind_assoc_u m2 (fun _ => m3) (fun _ => next.run) t).trans h
  unfold CheckOriginalSVEEnabled checkVectorMode
  simp only [Bool.false_eq_true, ↓reduceIte, Prog.run]
  rw [bind_ok_u (hRun.occLabel_run 1710 s), hSimd.askHost_run]
  rw [show bumpState 1710 s = s0 from rfl]
  rw [bind_assoc_u, bind_ok_u (by
    simp only [HaveSVE, hEnd.feature_run, sve] : HaveSVE () s = .ok true s)]
  rw [bind_assoc_u, bind_ok_u (by
    simp only [ArmFull.assert, PreSail.assert, ↓reduceIte, pure_apply_u] :
    ArmFull.assert true "sail-inputs/03-v8_base.sail:29260.20-29260.21" s = .ok () s)]
  rw [bind_assoc_u, bind_ok_u hb0]
  change _ = _
  rw [bind_assoc_u, bind_ok_u hPrio]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [bind_assoc_u]; refine bind_eq_of_ok hW12 ?_
  generalize BtiStep.bumpsState (hostSites s0.regs) s0 = s1 at hr1 ⊢
  have cfg1 : ReadyBtiStep.ExecutionConfig s1.regs := hr1.symm ▸ cfg
  rcases bool_cases_u (hostAt s0.regs) with hH | hH
  · simp only [hH, Bool.not_false, ↓reduceIte, Bool.false_eq_true, vectorTrap, testRegs,
      prog_test_run, VectorEnable.el1Blocked, el1FpenDisabled, el1_bits_eq_ne3]
    rw [bind_assoc_u, bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.CPACR_EL1 s1),
      bind_assoc_u]
    refine bind_eq_of_ok (el1Bits_eq _ s1 cfg1.el0) ?_
    rcases bool_cases_u
        (_get_CPACR_EL1_Type_ZEN (Register.CPACR_EL1.get s1.regs) != 3#2) with hZen | hZen
    · simp only [hZen, Bool.false_eq_true, ↓reduceIte]
      rw [bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.CPACR_EL1 s1), bind_assoc_u]
      refine bind_eq_of_ok (el1Bits_eq _ s1 cfg1.el0) ?_
      rcases bool_cases_u
          (_get_CPACR_EL1_Type_FPEN (Register.CPACR_EL1.get s1.regs) != 3#2) with hFpen | hFpen
      · simp only [hFpen, Bool.false_eq_true, ↓reduceIte,
          bind_ok_u (pure_apply_u () s1), bind_ok_u (pure_apply_u false s1)]
        repeat rw [bind_assoc_u]
        rw [bind_ok_u (PreSail.readReg_apply Register.PSTATE s1)]
        have hEl0 : (Register.PSTATE.get s1.regs).EL = EL0 := cfg1.el0
        simp only [hEl0, beq_self_eq_true, ↓reduceIte,
          bind_assoc_u, bind_ok_u (pure_apply_u true s1)]
        have hQ2 := hSimd.el2Query_run s1 cfg1.noAArch32Above cfg1.aa64el0
        have hr2 : (BtiStep.bumpsState (el2Sites s1.regs) s1).regs = s1.regs :=
          hBti.bumpsState_regs _ _
        dsimp only [checkVectorEL2]; rw [hSimd.askEL2_run, bind_ok_u hQ2]
        generalize BtiStep.bumpsState (el2Sites s1.regs) s1 = s2 at hr2 ⊢
        have cfg2 : ReadyBtiStep.ExecutionConfig s2.regs := hr2.symm ▸ cfg1
        rcases bool_cases_u (el2At s1.regs) with hEl2 | hEl2
        · simp only [hEl2, Bool.false_eq_true, ↓reduceIte, bind_ok_u (pure_apply_u () s2)]
          exact origEL3_run next s2 cfg2
        · have hHas2 : hasEL2 s2.regs = true := by
            rw [hr2]; simp only [el2At, Bool.and_eq_true] at hEl2; exact hEl2.1
          simp only [hEl2, ↓reduceIte]
          rw [bind_assoc_u]
          exact origEL2_body_run next _ s2 cfg2 hHas2 (origEL3_run next s2 cfg2)
      · simp only [hFpen, ↓reduceIte]
        repeat rw [bind_assoc_u]
        obtain ⟨e, t, hErr⟩ := ae_fpTrap_u EL1 s1
        rw [bind_err_u hErr, hSimd.fpTrap_result, hErr]
    · simp only [hZen, ↓reduceIte]
      obtain ⟨e, t, hErr⟩ := ae_sveTrap_u EL1 s1
      repeat rw [bind_assoc_u]
      rw [bind_err_u ((sveTrap_run EL1 s1 cfg1 rfl (by decide)).trans hErr), hErr]
  · simp only [hH, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    repeat rw [bind_assoc_u]
    rw [bind_ok_u (pure_apply_u b0 s1)]
    repeat rw [bind_assoc_u]
    rw [bind_ok_u (PreSail.readReg_apply Register.PSTATE s1)]
    have hEl0 : (Register.PSTATE.get s1.regs).EL = EL0 := cfg1.el0
    simp only [hEl0, beq_self_eq_true, ↓reduceIte,
      bind_assoc_u, bind_ok_u (pure_apply_u true s1)]
    have hQ2 := hSimd.el2Query_run s1 cfg1.noAArch32Above cfg1.aa64el0
    have hr2 : (BtiStep.bumpsState (el2Sites s1.regs) s1).regs = s1.regs :=
      hBti.bumpsState_regs _ _
    dsimp only [checkVectorEL2]; rw [hSimd.askEL2_run, bind_ok_u hQ2]
    generalize BtiStep.bumpsState (el2Sites s1.regs) s1 = s2 at hr2 ⊢
    have cfg2 : ReadyBtiStep.ExecutionConfig s2.regs := hr2.symm ▸ cfg1
    rcases bool_cases_u (el2At s1.regs) with hEl2 | hEl2
    · simp only [hEl2, Bool.false_eq_true, ↓reduceIte, bind_ok_u (pure_apply_u () s2)]
      exact origEL3_run next s2 cfg2
    · have hHas2 : hasEL2 s2.regs = true := by
        rw [hr2]; simp only [el2At, Bool.and_eq_true] at hEl2; exact hEl2.1
      simp only [hEl2, ↓reduceIte]
      rw [bind_assoc_u]; exact origEL2_body_run next _ s2 cfg2 hHas2 (origEL3_run next s2 cfg2)

end
end IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
