/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveAccessBase
public import IsaWitness.ModelIface.Decode.FormsStep.SveAccessOrig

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

private theorem sme_undef_bool_at_ok (site : Nat) (s : State) :
    ∃ b : Bool, (do (undefined_bool_at (← PreSail.occLabel site) ()) : SailM Bool) s =
      .ok b (bumpState site s) := by
  simp only [Bind.bind, EStateM.bind, hRun.occLabel_run, undefined_bool_at,
    PreSail.internal_pick_at, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  exact ⟨_, rfl⟩

private theorem smeEL3_run (next : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ((do
        let w__29 ← HaveEL EL3
        if w__29 then
          (do
            let w__30 ← readReg Register.CPTR_EL3
            if _get_CPTR_EL3_Type_ESM w__30 == 0#1 then
              (do
                SMEAccessTrap SMEExceptionType.SMEExceptionType_AccessTrap EL3
                let w__31 ← readReg Register.CPTR_EL3
                if _get_CPTR_EL3_Type_TFP w__31 == 1#1 then
                  AArch64_AdvSIMDFPAccessTrap EL3
                else pure ())
            else
              (do
                let w__31 ← readReg Register.CPTR_EL3
                if _get_CPTR_EL3_Type_TFP w__31 == 1#1 then
                  AArch64_AdvSIMDFPAccessTrap EL3
                else pure ()))
        else pure ()) >>= fun _ => next.run) s =
      (checkVectorEL3 true next).run s := by
  have h3eq := hSimd.haveEL3_eq s.regs cfg.noAArch32Above
  cases h3 : hasEL3 s.regs
  · simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3eq, h3, pure_apply_u,
      checkVectorEL3, vectorTrap, testRegs, prog_test_run,
      VectorEnable.el3Blocked, el3TrapEnabled, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  · cases hEsm : (_get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) == 0#1)
    · cases hTfp : (_get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get s.regs) == 1#1)
      · simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3eq, h3, PreSail.readReg_apply,
          hEsm, hTfp, pure_apply_u, checkVectorEL3, vectorTrap, testRegs, prog_test_run,
          VectorEnable.el3Blocked, el3TrapEnabled, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
      · simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3eq, h3, PreSail.readReg_apply,
          hEsm, hTfp, pure_apply_u, checkVectorEL3, vectorTrap, testRegs, prog_test_run,
          VectorEnable.el3Blocked, el3TrapEnabled, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
        obtain ⟨e, t, hErr⟩ := ae_fpTrap_u EL3 s
        rw [hErr, hSimd.fpTrap_result, hErr]
    · simp only [Bind.bind, EStateM.bind, hReg.haveEL_run, h3eq, h3, PreSail.readReg_apply,
        hEsm, pure_apply_u, checkVectorEL3, vectorTrap, testRegs, prog_test_run,
        VectorEnable.el3Blocked, el3TrapEnabled, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
        smeTrap_run .SMEExceptionType_AccessTrap EL3 s cfg]
      obtain ⟨e, t, hErr⟩ := ae_smeTrap_u 0#25 EL3 s
      rw [hErr]

private theorem smeEL2_body_run (next : Prog) (k : SailM Unit) (s1 : State)
    (cfg1 : ReadyBtiStep.ExecutionConfig s1.regs)
    (hk : k s1 = (checkVectorEL3 true next).run s1) :
    ((do
        let w__18 ← ((do
          if (← HaveVirtHostExt ()) then
            (do
              let w__17 ← readReg Register.HCR_EL2
              pure (_get_HCR_EL2_Type_E2H w__17 == 1#1))
          else pure false) : SailM Bool)
        if w__18 then
          (do
            let w__19 ← readReg Register.CPTR_EL2
            let b__2 := _get_CPTR_EL2_Type_SMEN w__19
            let disabled ← ((do
              if ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__2 0 0)) ==
                  (0#1 : BitVec 1)) then pure true
              else
                match b__2 with
                | 0b01 =>
                  if (← do let w__20 ← readReg Register.PSTATE; pure (w__20.EL == EL0)) then
                    (do let w__21 ← readReg Register.HCR_EL2
                        pure (_get_HCR_EL2_Type_TGE w__21 == 1#1))
                  else pure false
                | _ => pure false) : SailM Bool)
            if disabled then
              (do
                SMEAccessTrap SMEExceptionType.SMEExceptionType_AccessTrap EL2
                let w__23 ← readReg Register.CPTR_EL2
                let b__3 := _get_CPTR_EL2_Type_FPEN w__23
                let disabled ← ((do
                  if ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__3 0 0)) ==
                      (0#1 : BitVec 1)) then pure true
                  else
                    match b__3 with
                    | 0b01 =>
                      if (← do let w__24 ← readReg Register.PSTATE; pure (w__24.EL == EL0)) then
                        (do let w__25 ← readReg Register.HCR_EL2
                            pure (_get_HCR_EL2_Type_TGE w__25 == 1#1))
                      else pure false
                    | _ => pure false) : SailM Bool)
                if disabled then AArch64_AdvSIMDFPAccessTrap EL2 else pure ())
            else
              (do
                let w__23 ← readReg Register.CPTR_EL2
                let b__3 := _get_CPTR_EL2_Type_FPEN w__23
                let disabled ← ((do
                  if ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__3 0 0)) ==
                      (0#1 : BitVec 1)) then pure true
                  else
                    match b__3 with
                    | 0b01 =>
                      if (← do let w__24 ← readReg Register.PSTATE; pure (w__24.EL == EL0)) then
                        (do let w__25 ← readReg Register.HCR_EL2
                            pure (_get_HCR_EL2_Type_TGE w__25 == 1#1))
                      else pure false
                    | _ => pure false) : SailM Bool)
                if disabled then AArch64_AdvSIMDFPAccessTrap EL2 else pure ()))
        else
          (do
            let w__27 ← readReg Register.CPTR_EL2
            if _get_CPTR_EL2_Type_TSM w__27 == 1#1 then
              (do
                SMEAccessTrap SMEExceptionType.SMEExceptionType_AccessTrap EL2
                let w__28 ← readReg Register.CPTR_EL2
                if _get_CPTR_EL2_Type_TFP w__28 == 1#1 then AArch64_AdvSIMDFPAccessTrap EL2
                else pure ())
            else
              (do
                let w__28 ← readReg Register.CPTR_EL2
                if _get_CPTR_EL2_Type_TFP w__28 == 1#1 then AArch64_AdvSIMDFPAccessTrap EL2
                else pure ()))) >>= fun _ => k) s1 =
      (testRegs (VectorEnable.el2Blocked true) (vectorTrap true EL2)
        (testRegs el2TrapUsesFpen
          (testRegs el2TrapFpenDisabled (fpTrap EL2) (checkVectorEL3 true next))
          (testRegs el2TrapTfp (fpTrap EL2) (checkVectorEL3 true next)))).run s1 := by
  have hW18 : ((do
      if (← HaveVirtHostExt ()) then
        (do let w__17 ← readReg Register.HCR_EL2
            pure (_get_HCR_EL2_Type_E2H w__17 == 1#1))
      else pure false) : SailM Bool) s1 =
      .ok (el2TrapUsesFpen s1.regs) s1 := by
    unfold HaveVirtHostExt el2TrapUsesFpen
    rcases bool_cases_u (featureAt s1.regs .FEAT_VHE) with hVhe | hVhe <;>
      simp only [Bind.bind, EStateM.bind, hEnd.feature_run, hVhe, Bool.false_eq_true,
        Bool.false_and, Bool.true_and, ↓reduceIte, PreSail.readReg_apply, pure_apply_u]
  rw [bind_assoc_u, bind_ok_u hW18]
  simp only [vectorTrap, testRegs, prog_test_run, VectorEnable.el2Blocked, el2TrapFpenDisabled,
    el2TrapTfp, ↓reduceIte, show (featureAt s1.regs .FEAT_VHE &&
      (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s1.regs) == 1#1)) =
      el2TrapUsesFpen s1.regs from rfl]
  rcases bool_cases_u (el2TrapUsesFpen s1.regs) with hUses | hUses
  · simp only [hUses, Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.CPTR_EL2 s1)]
    rcases bool_cases_u (_get_CPTR_EL2_Type_TSM (Register.CPTR_EL2.get s1.regs) == 1#1)
      with hTsm | hTsm
    · simp only [hTsm, Bool.false_eq_true, ↓reduceIte]
      rw [bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.CPTR_EL2 s1)]
      rcases bool_cases_u (_get_CPTR_EL2_Type_TFP (Register.CPTR_EL2.get s1.regs) == 1#1)
        with hTfp | hTfp
      · simp only [hTfp, Bool.false_eq_true, ↓reduceIte, bind_ok_u (pure_apply_u () s1)]
        exact hk
      · simp only [hTfp, ↓reduceIte]
        obtain ⟨e, t, hErr⟩ := ae_fpTrap_u EL2 s1
        rw [bind_err_u hErr, hSimd.fpTrap_result, hErr]
    · simp only [hTsm, ↓reduceIte]
      obtain ⟨e, t, hErr⟩ := ae_smeTrap_u 0#25 EL2 s1
      rw [bind_assoc_u, bind_err_u
        ((smeTrap_run .SMEExceptionType_AccessTrap EL2 s1 cfg1).trans hErr), hErr]
  · simp only [hUses, Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.CPTR_EL2 s1), bind_assoc_u]
    refine bind_eq_of_ok (el2Bits_eq _ s1 cfg1.el0) ?_
    rcases bool_cases_u ((Sail.BitVec.extractLsb
        (_get_CPTR_EL2_Type_SMEN (Register.CPTR_EL2.get s1.regs)) 0 0 == 0#1) ||
        (_get_CPTR_EL2_Type_SMEN (Register.CPTR_EL2.get s1.regs) == 1#2 &&
        _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s1.regs) == 1#1)) with hSmen | hSmen
    · simp only [hSmen, Bool.false_eq_true, ↓reduceIte]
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
    · simp only [hSmen, ↓reduceIte]
      obtain ⟨e, t, hErr⟩ := ae_smeTrap_u 0#25 EL2 s1
      rw [bind_assoc_u, bind_err_u
        ((smeTrap_run .SMEExceptionType_AccessTrap EL2 s1 cfg1).trans hErr), hErr]

theorem checkSME_run (next : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (CheckSMEEnabled () >>= fun _ => next.run) s =
      (checkVectorMode true next).run s := by
  let s0 := bumpState 1711 s
  have hr0 : s0.regs = s.regs := rfl
  have cfg0 : ReadyBtiStep.ExecutionConfig s0.regs := cfg
  have hHost := hSimd.isInHost_run s0 cfg0.el0 cfg0.noAArch32Above cfg0.aa64el0
  have hr1 : (BtiStep.bumpsState (hostSites s0.regs) s0).regs = s.regs :=
    (hBti.bumpsState_regs _ _).trans hr0
  obtain ⟨b0, hb0⟩ := sme_undef_bool_at_ok 1711 s
  have hW4 : ((do
      if (← do
        if (← do let w__0 ← readReg Register.PSTATE; pure (w__0.EL == EL0)) then pure true
        else do let w__1 ← readReg Register.PSTATE; pure (w__1.EL == EL1))
      then (do let w__3 ← IsInHost (); pure (!w__3))
      else pure false) : SailM Bool) s0 =
      .ok (!hostAt s0.regs) (BtiStep.bumpsState (hostSites s0.regs) s0) := by
    simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, cfg0.el0, EL0,
      beq_self_eq_true, pure_apply_u, ↓reduceIte, hHost]
  unfold CheckSMEEnabled checkVectorMode
  simp only [↓reduceIte, Prog.run]
  rw [bind_ok_u (hRun.occLabel_run 1711 s), hSimd.askHost_run]
  rw [show bumpState 1711 s = s0 from rfl]
  rw [bind_assoc_u, bind_ok_u hb0]
  rw [bind_assoc_u]; refine bind_eq_of_ok hW4 ?_
  generalize BtiStep.bumpsState (hostSites s0.regs) s0 = s1 at hr1 ⊢
  have cfg1 : ReadyBtiStep.ExecutionConfig s1.regs := hr1.symm ▸ cfg
  rcases bool_cases_u (hostAt s0.regs) with hH | hH
  · simp only [hH, Bool.not_false, ↓reduceIte, Bool.false_eq_true, vectorTrap, testRegs,
      prog_test_run, VectorEnable.el1Blocked, el1FpenDisabled, el1_bits_eq_ne3]
    rw [bind_assoc_u, bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.CPACR_EL1 s1),
      bind_assoc_u]
    refine bind_eq_of_ok (el1Bits_eq _ s1 cfg1.el0) ?_
    rcases bool_cases_u
        (_get_CPACR_EL1_Type_SMEN (Register.CPACR_EL1.get s1.regs) != 3#2) with hSmen | hSmen
    · simp only [hSmen, Bool.false_eq_true, ↓reduceIte]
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
          exact smeEL3_run next s2 cfg2
        · simp only [hEl2, ↓reduceIte]
          rw [bind_assoc_u]
          exact smeEL2_body_run next _ s2 cfg2 (smeEL3_run next s2 cfg2)
      · simp only [hFpen, ↓reduceIte]
        repeat rw [bind_assoc_u]
        obtain ⟨e, t, hErr⟩ := ae_fpTrap_u EL1 s1
        rw [bind_err_u hErr, hSimd.fpTrap_result, hErr]
    · simp only [hSmen, ↓reduceIte]
      obtain ⟨e, t, hErr⟩ := ae_smeTrap_u 0#25 EL1 s1
      repeat rw [bind_assoc_u]
      rw [bind_err_u ((smeTrap_run .SMEExceptionType_AccessTrap EL1 s1 cfg1).trans hErr), hErr]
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
      exact smeEL3_run next s2 cfg2
    · simp only [hEl2, ↓reduceIte]
      rw [bind_assoc_u]
      exact smeEL2_body_run next _ s2 cfg2 (smeEL3_run next s2 cfg2)

private theorem checkVectorMode_preserves (stream : Bool) (s t : State)
    (h : (checkVectorMode stream .done).run s = .ok () t) : t.regs = s.regs := by
  simp only [checkVectorMode, Prog.run] at h
  rw [bind_ok_u (hRun.occLabel_run _ s), hSimd.askHost_run] at h
  have h1 : ∀ u, (checkVectorEL2 stream .done).run u = .ok () t → t.regs = u.regs := by
    intro u hu
    simp only [checkVectorEL2, hSimd.askEL2_run] at hu
    have h3 : ∀ v, (checkVectorEL3 stream .done).run v = .ok () t → t.regs = v.regs := by
      intro v hv
      simp only [checkVectorEL3, vectorTrap, checkEL3, testRegs, prog_test_run] at hv
      split at hv
      · cases stream <;> simp only [↓reduceIte, Bool.false_eq_true, testRegs, prog_test_run] at hv
        · split at hv
          · exact nomatch hv
          · obtain ⟨e, f, hErr⟩ := ae_sveTrap_u EL3 v; rw [hErr] at hv; cases hv
        · obtain ⟨e, f, hErr⟩ := ae_smeTrap_u 0#25 EL3 v; rw [hErr] at hv; cases hv
      · cases stream <;> simp only [↓reduceIte, Bool.false_eq_true, testRegs, prog_test_run] at hv
        · split at hv
          · split at hv
            · exact nomatch hv
            · obtain ⟨e, f, hErr⟩ := ae_fpTrap_u EL3 v
              rw [hSimd.fpTrap_result, hErr] at hv; cases hv
          · cases hv; rfl
        · split at hv
          · obtain ⟨e, f, hErr⟩ := ae_fpTrap_u EL3 v; rw [hSimd.fpTrap_result, hErr] at hv; cases hv
          · cases hv; rfl
    cases hEl2 : el2At u.regs
    · simp only [hEl2, Bool.false_eq_true, ↓reduceIte] at hu
      exact (h3 _ hu).trans (hBti.bumpsState_regs _ _)
    · simp only [hEl2, ↓reduceIte, vectorTrap, testRegs, prog_test_run] at hu
      split at hu
      · cases stream <;> simp only [↓reduceIte, Bool.false_eq_true] at hu
        · obtain ⟨e, f, hErr⟩ := ae_sveTrap_u EL2 _; rw [hErr] at hu; cases hu
        · obtain ⟨e, f, hErr⟩ := ae_smeTrap_u 0#25 EL2 _; rw [hErr] at hu; cases hu
      · split at hu <;> split at hu
        · obtain ⟨e, f, hErr⟩ := ae_fpTrap_u EL2 _; rw [hSimd.fpTrap_result, hErr] at hu; cases hu
        · exact (h3 _ hu).trans (hBti.bumpsState_regs _ _)
        · obtain ⟨e, f, hErr⟩ := ae_fpTrap_u EL2 _; rw [hSimd.fpTrap_result, hErr] at hu; cases hu
        · exact (h3 _ hu).trans (hBti.bumpsState_regs _ _)
  cases stream <;> simp only [↓reduceIte, Bool.false_eq_true] at h h1
  · cases hH : hostAt (bumpState 1710 s).regs
    · simp only [hH, Bool.false_eq_true, ↓reduceIte, vectorTrap, testRegs, prog_test_run] at h
      split at h
      · obtain ⟨e, f, hErr⟩ := ae_sveTrap_u EL1 _; rw [hErr] at h; cases h
      · split at h
        · obtain ⟨e, f, hErr⟩ := ae_fpTrap_u EL1 _; rw [hSimd.fpTrap_result, hErr] at h; cases h
        · exact ((h1 _ h).trans (hBti.bumpsState_regs _ _)).trans (hReg.bump_regs _ _)
    · simp only [hH, ↓reduceIte] at h
      exact ((h1 _ h).trans (hBti.bumpsState_regs _ _)).trans (hReg.bump_regs _ _)
  · cases hH : hostAt (bumpState 1711 s).regs
    · simp only [hH, Bool.false_eq_true, ↓reduceIte, vectorTrap, testRegs, prog_test_run] at h
      split at h
      · obtain ⟨e, f, hErr⟩ := ae_smeTrap_u 0#25 EL1 _; rw [hErr] at h; cases h
      · split at h
        · obtain ⟨e, f, hErr⟩ := ae_fpTrap_u EL1 _; rw [hSimd.fpTrap_result, hErr] at h; cases h
        · exact ((h1 _ h).trans (hBti.bumpsState_regs _ _)).trans (hReg.bump_regs _ _)
    · simp only [hH, ↓reduceIte] at h
      exact ((h1 _ h).trans (hBti.bumpsState_regs _ _)).trans (hReg.bump_regs _ _)

theorem checkSVE_preserves (s t : State)
    (h : (checkSVE .done).run s = .ok () t) : t.regs = s.regs := by
  simp only [checkSVE, testRegs, prog_test_run] at h
  split at h
  · exact checkVectorMode_preserves true s t h
  · split at h
    · -- `checkVectorMode true (smeTrap 2#25 EL0)` cannot return `.ok () t`!
      -- checkVectorMode true (smeTrap 2#25 EL0) always errors
      exfalso
      have hNoOk : ∀ u, (checkVectorMode true (smeTrap 2#25 EL0)).run u ≠ .ok () t := by
        intro u hu
        simp only [checkVectorMode, Prog.run, ↓reduceIte] at hu
        rw [bind_ok_u (hRun.occLabel_run 1711 u), hSimd.askHost_run] at hu
        have h1 : ∀ v, (checkVectorEL2 true (smeTrap 2#25 EL0)).run v ≠ .ok () t := by
          intro v hv
          simp only [checkVectorEL2, hSimd.askEL2_run] at hv
          have h3 : ∀ w, (checkVectorEL3 true (smeTrap 2#25 EL0)).run w ≠ .ok () t := by
            intro w hw
            simp only [checkVectorEL3, vectorTrap, testRegs, prog_test_run, ↓reduceIte] at hw
            split at hw
            · obtain ⟨e, f, hErr⟩ := ae_smeTrap_u 0#25 EL3 w; rw [hErr] at hw; cases hw
            · split at hw
              · obtain ⟨e, f, hErr⟩ := ae_fpTrap_u EL3 w
                rw [hSimd.fpTrap_result, hErr] at hw; cases hw
              · obtain ⟨e, f, hErr⟩ := ae_smeTrap_u 2#25 EL0 w; rw [hErr] at hw; cases hw
          cases hEl2 : el2At v.regs
          · simp only [hEl2, Bool.false_eq_true, ↓reduceIte] at hv; exact h3 _ hv
          · simp only [hEl2, ↓reduceIte, vectorTrap, testRegs, prog_test_run] at hv
            split at hv
            · obtain ⟨e, f, hErr⟩ := ae_smeTrap_u 0#25 EL2 _; rw [hErr] at hv; cases hv
            · split at hv <;> split at hv
              · obtain ⟨e, f, hErr⟩ := ae_fpTrap_u EL2 _
                rw [hSimd.fpTrap_result, hErr] at hv; cases hv
              · exact h3 _ hv
              · obtain ⟨e, f, hErr⟩ := ae_fpTrap_u EL2 _
                rw [hSimd.fpTrap_result, hErr] at hv; cases hv
              · exact h3 _ hv
        cases hH : hostAt (bumpState 1711 u).regs
        · simp only [hH, Bool.false_eq_true, ↓reduceIte, vectorTrap, testRegs, prog_test_run] at hu
          split at hu
          · obtain ⟨e, f, hErr⟩ := ae_smeTrap_u 0#25 EL1 _; rw [hErr] at hu; cases hu
          · split at hu
            · obtain ⟨e, f, hErr⟩ := ae_fpTrap_u EL1 _
              rw [hSimd.fpTrap_result, hErr] at hu; cases hu
            · exact h1 _ hu
        · simp only [hH, ↓reduceIte] at hu; exact h1 _ hu
      exact hNoOk s h
    · exact checkVectorMode_preserves false s t h

theorem checkSVE_run (next : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (avail : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true) :
    (CheckSVEEnabled () >>= fun _ => next.run) s = (checkSVE next).run s := by
  have hSmeCond : ∀ (b1 b2 : Bool),
      featureAt s.regs .FEAT_SME = b1 → featureAt s.regs .FEAT_SVE = b2 →
      ((do if (← HaveSME ()) then (HaveSVE () >>= fun w => pure (!w)) else pure false) :
        SailM Bool) s = .ok (b1 && !b2) s := by
    intro b1 b2 h1 h2
    cases b1 <;> simp only [Bind.bind, EStateM.bind, HaveSME, HaveSVE, hEnd.feature_run, h1, h2,
      Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte, pure_apply_u]
  have hSmCond : ∀ (b1 : Bool) (sm : BitVec 1),
      featureAt s.regs .FEAT_SME = b1 → s.regs.PSTATE.SM = sm →
      ((HaveSME () >>= fun b => if b then
          (readReg Register.PSTATE >>= fun w => pure (w.SM == 1#1))
        else pure false) : SailM Bool) s = .ok (b1 && (sm == 1#1)) s := by
    intro b1 sm h1 h2
    cases b1 <;> simp only [Bind.bind, EStateM.bind, HaveSME, hEnd.feature_run, h1,
      PreSail.readReg_apply, show (Register.PSTATE.get s.regs).SM = sm from h2,
      Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte, pure_apply_u]
  unfold CheckSVEEnabled checkSVE
  simp only [streaming, testRegs, prog_test_run]
  cases hs : featureAt s.regs .FEAT_SME <;> cases hv : featureAt s.regs .FEAT_SVE <;>
    rcases bit1_cases_u s.regs.PSTATE.SM with sm | sm
  · simp [hs, hv] at avail
  · simp [hs, hv] at avail
  · rw [bind_assoc_u]; refine bind_eq_of_ok (hSmCond false 0#1 hs sm) ?_
    simp only [hs, hv, sm, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc_u]; refine bind_eq_of_ok (hSmeCond false true hs hv) ?_
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact checkOriginalSVE_run next s cfg hv
  · rw [bind_assoc_u]; refine bind_eq_of_ok (hSmCond false 1#1 hs sm) ?_
    simp only [hs, hv, sm, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc_u]; refine bind_eq_of_ok (hSmeCond false true hs hv) ?_
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact checkOriginalSVE_run next s cfg hv
  · rw [bind_assoc_u]; refine bind_eq_of_ok (hSmCond true 0#1 hs sm) ?_
    simp only [hs, hv, sm, show (0#1 == 1#1) = false from rfl, Bool.and_false,
      Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc_u]; refine bind_eq_of_ok (hSmeCond true false hs hv) ?_
    simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
    unfold CheckStreamingSVEEnabled
    rw [← checkSME_run (smeTrap 2#25 EL0) s cfg, bind_assoc_u]
    cases hC : CheckSMEEnabled () s with
    | error e t =>
      rw [bind_err_u hC, bind_err_u hC]
    | ok v t =>
      cases v
      rw [bind_ok_u hC, bind_ok_u hC]
      have ht : t.regs = s.regs := by
        have hId := checkSME_run .done s cfg
        rw [bind_ok_u hC] at hId
        exact checkVectorMode_preserves true s t hId.symm
      have cfgT : ReadyBtiStep.ExecutionConfig t.regs := ht.symm ▸ cfg
      have smT : (Register.PSTATE.get t.regs).SM = 0#1 := ht.symm ▸ sm
      have elT : (Register.PSTATE.get t.regs).EL = EL0 := cfgT.el0
      repeat rw [bind_assoc_u]
      rw [bind_ok_u (PreSail.readReg_apply Register.PSTATE t)]
      simp only [smT, beq_self_eq_true, ↓reduceIte]
      rw [bind_assoc_u, bind_ok_u (PreSail.readReg_apply Register.PSTATE t), elT]
      obtain ⟨e, f, hErr⟩ := ae_smeTrap_u 2#25 EL0 t
      rw [bind_err_u ((smeTrap_run .SMEExceptionType_NotStreaming EL0 t cfgT).trans hErr), hErr]
  · rw [bind_assoc_u]; refine bind_eq_of_ok (hSmCond true 1#1 hs sm) ?_
    simp only [hs, hv, sm, beq_self_eq_true, Bool.true_and, ↓reduceIte]
    exact checkSME_run next s cfg
  · rw [bind_assoc_u]; refine bind_eq_of_ok (hSmCond true 0#1 hs sm) ?_
    simp only [hs, hv, sm, show (0#1 == 1#1) = false from rfl, Bool.and_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc_u]; refine bind_eq_of_ok (hSmeCond true true hs hv) ?_
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact checkOriginalSVE_run next s cfg hv
  · rw [bind_assoc_u]; refine bind_eq_of_ok (hSmCond true 1#1 hs sm) ?_
    simp only [hs, hv, sm, beq_self_eq_true, Bool.true_and, ↓reduceIte]
    exact checkSME_run next s cfg

end
end IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
