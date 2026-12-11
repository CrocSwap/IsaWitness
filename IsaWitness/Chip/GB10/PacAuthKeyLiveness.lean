/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.PacAuthLiveness
import all IsaWitness.Chip.GB10.PacAuthLiveness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

private theorem bitDraw_ok (n w : Nat) (s : State) :
    ∃ value, (do let l ← PreSail.occLabel n; undefined_bitvector_at l w) s =
      .ok value (bumpState n s) := ⟨_, rfl⟩

private theorem boolDraw_ok (n : Nat) (s : State) :
    ∃ value, (do let l ← PreSail.occLabel n; undefined_bool_at l ()) s =
      .ok value (bumpState n s) := ⟨_, rfl⟩

private theorem readBind {α β : Type} (reg : RegisterRef Regs α) (rest : α → SailM β) (s : State) :
    (readReg reg >>= rest) s = rest (reg.get s.regs) s := rfl

private theorem pacS1Regime_ok (s : State) (user : Debug.UserCtx s)
    (has3 : haveEL s.regs EL3 = true) (host : SimdAccess.hostAt s.regs = true) :
    ∃ t, S1TranslationRegime__1 () s = .ok EL2 t ∧ t.regs = s.regs := by
  obtain ⟨t, mode, regs⟩ := gb10_s1Regime_vhe s user has3 host
  refine ⟨t, ?_, regs⟩
  simp only [S1TranslationRegime__1, readBind, Std.pstate_get, user.el0]
  exact mode

private theorem el3SddOff (s : State) (running : haltedAt s.regs = false) :
    EL3SDDUndefPriority () s = .ok false s ∧ EL3SDDUndef () s = .ok false s := by
  constructor <;> simp only [EL3SDDUndefPriority, EL3SDDUndef, Bind.bind, EStateM.bind, Std.halted_run,
    running, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]

private def KeyResult (result : EStateM.Result (Sail.Error exception) State (BitVec 64)) : Prop :=
  ∃ final, (∃ value, result = .ok value final) ∨ result = .error (.User (.Error_ExceptionTaken ())) final

private noncomputable def keyContinue (ptr modifier : BitVec 64) (key : BitVec 128) (keyNumber : BitVec 1)
    (site2 site3 : Nat) (enable : BitVec 1) (trapEL2 trapEL3 : Bool) : SailM (BitVec 64) := do
  if enable == 0#1 then pure ptr else do
    let priority ← (if trapEL3 then EL3SDDUndefPriority () else pure false)
    if priority then sailThrow (.Error_Undefined ()) else if trapEL2 then do
      TrapPACUse EL2
      let l ← occLabel site2
      undefined_bitvector_at l 64
    else if trapEL3 then do
      let blocked ← EL3SDDUndef ()
      if blocked then sailThrow (.Error_Undefined ()) else do
        TrapPACUse EL3
        let l ← occLabel site3
        undefined_bitvector_at l 64
    else Auth ptr modifier key false keyNumber false

private theorem keyTail (ptr modifier : BitVec 64) (key : BitVec 128) (keyNumber enable : BitVec 1)
    (trapEL3 : Bool) (site2 site3 : Nat) (s : State)
    (user : Debug.UserCtx s) (running : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) (ns : NonSecureCycle s.regs) :
    KeyResult (keyContinue ptr modifier key keyNumber site2 site3 enable false trapEL3 s) := by
  unfold keyContinue
  by_cases disabled : (enable == 0#1) = true
  · exact ⟨s, Or.inl ⟨ptr, by simp only [disabled, ↓reduceIte, pure_apply]⟩⟩
  simp only [disabled]
  cases trapEL3
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact gb10_auth_vhe_outcome ptr modifier key keyNumber s user running quiet latch shape t1sz ns
  · obtain ⟨final, entered⟩ := gb10_pacTrap_taken EL3 s user running quiet latch shape.hardware.full
      (by decide) ns.2.1 (by intro h; cases h)
    have gates := el3SddOff s running
    refine ⟨final, Or.inr ?_⟩
    simp only [↓reduceIte, bind, EStateM.bind, gates.1, gates.2, entered, Bool.false_eq_true]

private theorem frontFacts (s : State) (user : Debug.UserCtx s) (shape : VheWitnessShape s)
    (ns : NonSecureCycle s.regs) :
    ∃ (stage after : State) (enabled : Bool),
      S1TranslationRegime__1 () s = .ok EL2 stage ∧
      EL2Enabled () stage = .ok enabled after ∧ after.regs = s.regs ∧ stage.regs = s.regs := by
  obtain ⟨stage, mode, same⟩ := pacS1Regime_ok s user ns.2.1 (vheHostAt shape)
  exact ⟨stage, _, _, mode, el2Enabled_run stage, (el2Enabled_regs stage).trans same, same⟩

private noncomputable def pacEl0Controls (readEL1 readEL2 : BitVec 64 → BitVec 1) :
    SailM ((BitVec 1) × Bool × Bool) := do
  let w__3 ← (( do (S1TranslationRegime__1 ()) ) : SailM (BitVec 2) )
  let IsEL1Regime : Bool := (w__3 == EL1)
  let w__6 ← (( do
    if (IsEL1Regime : Bool)
    then
      (do
        let w__4 ← (( do readReg Register.SCTLR_EL1 ) : SailM (BitVec 64) )
        (pure ((readEL1 w__4))))
    else
      (do
        let w__5 ← (( do readReg Register.SCTLR_EL2 ) : SailM (BitVec 64) )
        (pure ((readEL2 w__5)))) ) : SailM (BitVec 1) )
  let Enable := (w__6 : (BitVec 1))
  let w__13 ← (( do
    if ((← do
         if ((← do
              (EL2Enabled ())) : Bool)
         then
           (do
             let w__8 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
             (pure ((((_get_HCR_EL2_Type_API w__8) == 0#1) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        if ((← do
             let w__10 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
             (pure ((((_get_HCR_EL2_Type_TGE w__10) == 0#1) : Bool)))) : Bool)
        then (pure true)
        else
          (do
            let w__11 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
            (pure ((((_get_HCR_EL2_Type_E2H w__11) == 0#1) : Bool)))))
    else (pure false) ) : SailM Bool )
  let TrapEL2 := (w__13 : Bool)
  let w__16 ← (( do
    if ((← do
         (HaveEL EL3)) : Bool)
    then
      (do
        let w__15 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
        (pure ((((_get_SCR_EL3_Type_API w__15) == 0#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let TrapEL3 := (w__16 : Bool)
  (pure ((Enable, TrapEL2, TrapEL3)))

private theorem pacEl0Controls_run (readEL1 readEL2 : BitVec 64 → BitVec 1) (s : State)
    (user : Debug.UserCtx s) (shape : VheWitnessShape s) (ns : NonSecureCycle s.regs) :
    ∃ after, pacEl0Controls readEL1 readEL2 s =
      .ok (readEL2 (Register.SCTLR_EL2.get s.regs), false,
        _get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1) after ∧ after.regs = s.regs := by
  obtain ⟨stage, after, el2, regMode, secondLevel, afterRegs, stageRegs⟩ := frontFacts s user shape ns
  have level3 : HaveEL EL3 after = .ok true after := by
    rw [IsaWitness.Std.Regime.haveEL_run, afterRegs, ns.2.1]
  have tgeBit : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 0#1) = false := by
    rw [shape.hcr]
    decide
  have e2hBit : (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) == 0#1) = false := by
    rw [shape.hcr]
    decide
  have apiBit : (_get_HCR_EL2_Type_API (Register.HCR_EL2.get s.regs) == 0#1) = true := by
    rw [shape.hcr]
    decide
  refine ⟨after, ?_, afterRegs⟩
  unfold pacEl0Controls
  cases el2 <;>
    simp only [bind_assoc, pure_bind, Regime.bind_okS regMode, show (EL2 == EL1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, readBind, stageRegs, afterRegs, Regime.bind_okS secondLevel,
      apiBit, tgeBit, e2hBit, Regime.bind_okS level3, pure_apply]

private noncomputable def keyControls
    (readEL1 readEL2 readEL3 : BitVec 64 → BitVec 1)
    (questionMark : BitVec 2) (Enable : BitVec 1) (TrapEL2 TrapEL3 : Bool) :
    SailM (BitVec 1 × Bool × Bool) :=
  (( do
    if ((questionMark == EL0) : Bool)
    then pacEl0Controls readEL1 readEL2
    else
      (do
        if ((questionMark == EL1) : Bool)
        then
          (do
            let w__17 ← (( do readReg Register.SCTLR_EL1 ) : SailM (BitVec 64) )
            let Enable := ((readEL1 w__17) : (BitVec 1))
            let w__20 ← (( do
              if ((← do
                   (EL2Enabled ())) : Bool)
              then
                (do
                  let w__19 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure ((((_get_HCR_EL2_Type_API w__19) == 0#1) : Bool))))
              else (pure false) ) : SailM Bool )
            let TrapEL2 := (w__20 : Bool)
            let w__23 ← (( do
              if ((← do
                   (HaveEL EL3)) : Bool)
              then
                (do
                  let w__22 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
                  (pure ((((_get_SCR_EL3_Type_API w__22) == 0#1) : Bool))))
              else (pure false) ) : SailM Bool )
            let TrapEL3 := (w__23 : Bool)
            (pure ((Enable, TrapEL2, TrapEL3))))
        else
          (do
            if ((questionMark == EL2) : Bool)
            then
              (do
                let w__24 ← (( do readReg Register.SCTLR_EL2 ) : SailM (BitVec 64) )
                let Enable := ((readEL2 w__24) : (BitVec 1))
                let TrapEL2 : Bool := false
                let w__27 ← (( do
                  if ((← do
                       (HaveEL EL3)) : Bool)
                  then
                    (do
                      let w__26 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
                      (pure ((((_get_SCR_EL3_Type_API w__26) == 0#1) : Bool))))
                  else (pure false) ) : SailM Bool )
                let TrapEL3 := (w__27 : Bool)
                (pure ((Enable, TrapEL2, TrapEL3))))
            else
              (do
                if ((questionMark == EL3) : Bool)
                then
                  (do
                    let w__28 ← (( do readReg Register.SCTLR_EL3 ) : SailM (BitVec 64) )
                    let Enable := ((readEL3 w__28) : (BitVec 1))
                    let TrapEL2 : Bool := false
                    let TrapEL3 : Bool := false
                    (pure ((Enable, TrapEL2, TrapEL3))))
                else (pure ((Enable, TrapEL2, TrapEL3)))))) ) : SailM ((BitVec 1) × Bool × Bool) )

private theorem keyControls_el0
    (readEL1 readEL2 readEL3 : BitVec 64 → BitVec 1)
    (Enable : BitVec 1) (TrapEL2 TrapEL3 : Bool) :
    keyControls readEL1 readEL2 readEL3 (0#2) Enable TrapEL2 TrapEL3 =
      pacEl0Controls readEL1 readEL2 := rfl

private noncomputable def authFromControls
    (hi lo : RegisterRef Regs (BitVec 64)) (site : Nat)
    (readEL1 readEL2 readEL3 : BitVec 64 → BitVec 1)
    (ptr modifier : BitVec 64) (keyNumber : BitVec 1) (site2 site3 : Nat) :
    SailM (BitVec 64) := do
  let trap2 ← ((do undefined_bool_at (← ArmFull.occLabel site) ()) : SailM Bool)
  let trap3 ← ((do undefined_bool_at (← ArmFull.occLabel (site + 1)) ()) : SailM Bool)
  let enable ← ((do undefined_bitvector_at (← ArmFull.occLabel (site + 2)) 1) : SailM (BitVec 1))
  let top ← readReg hi
  let bot ← readReg lo
  let ps ← readReg Register.PSTATE
  let (en, at2, at3) ← keyControls readEL1 readEL2 readEL3 ps.EL enable trap2 trap3
  keyContinue ptr modifier
    (Sail.BitVec.extractLsb top 63 0 +++ Sail.BitVec.extractLsb bot 63 0)
    keyNumber site2 site3 en at2 at3

private theorem authIA_factor (ptr modifier : BitVec 64) :
    AuthIA ptr modifier false =
      authFromControls Register.APIAKeyHi_EL1 Register.APIAKeyLo_EL1 1323
        _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA
        ptr modifier 0#1 1327 1326 := rfl

private theorem authIB_factor (ptr modifier : BitVec 64) :
    AuthIB ptr modifier false =
      authFromControls Register.APIBKeyHi_EL1 Register.APIBKeyLo_EL1 1328
        _get_SCTLR_EL1_Type_EnIB _get_SCTLR_EL2_Type_EnIB _get_SCTLR_EL3_Type_EnIB
        ptr modifier 1#1 1332 1331 := rfl


private theorem authFromControls_outcome
    (hi lo : RegisterRef Regs (BitVec 64)) (site : Nat)
    (readEL1 readEL2 readEL3 : BitVec 64 → BitVec 1)
    (ptr modifier : BitVec 64) (keyNumber : BitVec 1) (site2 site3 : Nat) (s : State)
    (user : Debug.UserCtx s) (running : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) (ns : NonSecureCycle s.regs) :
    KeyResult (authFromControls hi lo site readEL1 readEL2 readEL3 ptr modifier keyNumber site2 site3 s) := by
  let a := bumpState site s
  let b := bumpState (site + 1) a
  let c := bumpState (site + 2) b
  obtain ⟨trap2, drawA⟩ := boolDraw_ok site s
  obtain ⟨trap3, drawB⟩ := boolDraw_ok (site + 1) a
  obtain ⟨enable, drawC⟩ := bitDraw_ok (site + 2) 1 b
  change (do let l ← ArmFull.occLabel site; undefined_bool_at l () : SailM Bool) s = .ok trap2 a at drawA
  change (do let l ← ArmFull.occLabel (site + 1); undefined_bool_at l () : SailM Bool) a = .ok trap3 b at drawB
  change (do let l ← ArmFull.occLabel (site + 2); undefined_bitvector_at l 1 : SailM (BitVec 1)) b = .ok enable c at drawC
  have cRegs : c.regs = s.regs := rfl
  obtain ⟨after, controls, regs⟩ := pacEl0Controls_run readEL1 readEL2 c (userCtx_congr user cRegs)
    (sameVheShape shape cRegs) (cRegs.symm ▸ ns)
  have same := regs.trans cRegs
  unfold authFromControls
  rw [Regime.bind_okS drawA, Regime.bind_okS drawB, Regime.bind_okS drawC,
    readBind, readBind, readBind, Std.pstate_get, cRegs, user.el0, keyControls_el0,
    Regime.bind_okS controls]
  exact keyTail _ _ _ _ _ _ _ _ after (userCtx_congr user same) (same.symm ▸ running)
    (show CatchQuiet after from by unfold CatchQuiet at *; rwa [same]) (same.symm ▸ latch)
    (sameVheShape shape same) (same.symm ▸ t1sz) (same.symm ▸ ns)

/-- The two literal Auth key wrappers take the VHE instruction regime,
the actual enable bits and key registers, and any routed EL3 exception. -/
theorem gb10_authKey_vhe_outcome (keyA : Bool) (ptr modifier : BitVec 64) (s : State)
    (user : Debug.UserCtx s) (running : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) (ns : NonSecureCycle s.regs) :
    ∃ final, (∃ value, (if keyA then AuthIA ptr modifier false else AuthIB ptr modifier false) s = .ok value final) ∨
      (if keyA then AuthIA ptr modifier false else AuthIB ptr modifier false) s =
        .error (.User (.Error_ExceptionTaken ())) final := by
  change KeyResult ((if keyA then AuthIA ptr modifier false else AuthIB ptr modifier false) s)
  cases keyA
  · simp only [Bool.false_eq_true, ↓reduceIte, authIB_factor]
    exact authFromControls_outcome _ _ _ _ _ _ _ _ _ _ _ s user running quiet latch shape t1sz ns
  · simp only [↓reduceIte, authIA_factor]
    exact authFromControls_outcome _ _ _ _ _ _ _ _ _ _ _ s user running quiet latch shape t1sz ns

end IsaWitness.Chip.GB10
end
