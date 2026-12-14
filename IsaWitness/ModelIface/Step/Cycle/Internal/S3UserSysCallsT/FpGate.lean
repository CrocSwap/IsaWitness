/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.SysRegNonFp
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof

@[expose] public noncomputable section
/-!
# S3 UserSysCallsT: FP `UserSysReg` Reads and Writes (`FPCR`/`FPSR`) (D1059)

Discharges `UserSysOp.read` and `UserSysOp.write` for `.fpcr` and `.fpsr`, using
`SysTableWrappers.Facts`, `SysTableFpGate.Facts`, `SysTableCore.Facts`, and `SysTablePmu.Facts`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.SysTable
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3TimedWait

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

/-- Trap handler premise for `AArch64_SystemAccessTrap` with `ec ∈ {0, 7}` to EL1/EL2. -/
abbrev Trap07OK (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ v target ec, ExecInvW W sX v → (ec = 0 ∨ ec = 7) →
    (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
    ∃ final, AArch64_SystemAccessTrap target ec v =
      .error (.User (.Error_ExceptionTaken ())) final ∧ E final

/-- EL3 FP trap premise (`AArch64_SystemAccessTrap 3#2 7`) when `HaveEL EL3 ∧ CPTR_EL3.TFP = 1`. -/
abbrev FpEl3OK (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ v, ExecInvW W sX v →
    haveEL v.regs EL3 = true →
    _get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get v.regs) = 1#1 →
    ∃ final, AArch64_SystemAccessTrap 3#2 7 v =
      .error (.User (.Error_ExceptionTaken ())) final ∧ E final

namespace FpSteps

theorem halted_false_of_execInvW [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    Halted () u = .ok false u := by
  rw [IsaWitness.Std.halted_run u, IsaWitness.Std.UserView.haltedAt_of_off hI.1.1.1.1.off]

theorem trap07_stepOK {W : Footprint} {sX v : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hIv : ExecInvW W sX v) (target : BitVec 2) (ec : Int)
    (hec : ec = 0 ∨ ec = 7)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) :
    StepOK (ExecW sX) Iw E (AArch64_SystemAccessTrap target ec v) := by
  obtain ⟨final, hRun, hE⟩ := hTrap07 v target ec hIv hec hT
  rw [hRun]; exact ⟨by decide, by simpa [IsExceptionTaken] using hE⟩

theorem el2_step_same [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    ∃ s', EL2Enabled () u = .ok (SimdAccess.el2At u.regs) s' ∧
      ExecInvW W sX s' ∧ s'.regs = u.regs := by
  have hRun := el2Enabled_run_u u hI.1.1.1.1.user.noAArch32Above hI.1.1.1.1.user.aa64el0
  have hSame := bumpsState_same (el2Sites u.regs) u
  exact ⟨_, hRun, execInvW_of_same hI hSame.1 hSame.2.1 hSame.2.2.1, hSame.1⟩

theorem fpStep5_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hEl3 : FpEl3OK W sX E) (hI : ExecInvW W sX u)
    (sdd : BitVec 1) (pass : SailM Unit)
    (hPass : ∀ v, ExecInvW W sX v → StepOK (ExecW sX) Iw E (pass v)) :
    StepOK (ExecW sX) Iw E
      ((do
        let w__34 ← ((do
          pure ((← HaveEL EL3) && (_get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get u.regs) == 1#1))) :
          SailM Bool)
        if w__34 then
          (do
            let w__36 ← ((do pure ((← Halted ()) && (sdd == 1#1))) : SailM Bool)
            if w__36 then sailThrow (exception.Error_Undefined ())
            else AArch64_SystemAccessTrap EL3 (BitVec.toNat 0x07#8))
        else pass) u) := by
  simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, Regime.haveEL_run]
  cases h3El : haveEL u.regs EL3
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hPass u hI
  · simp only [Bool.true_and]
    cases hTfp : (_get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get u.regs) == 1#1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hPass u hI
    · simp only [↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure,
        halted_false_of_execInvW hI, Bool.false_and, Bool.false_eq_true]
      obtain ⟨final, hRun, hE⟩ := hEl3 u hI h3El (beq_iff_eq.1 hTfp)
      have h7 : ((BitVec.toNat 0x07#8 : Nat) : Int) = 7 := rfl
      have hE3 : (EL3 : BitVec 2) = 3#2 := rfl
      rw [hE3, h7, hRun]
      exact ⟨by decide, by simpa [IsExceptionTaken] using hE⟩

theorem fpStepEl2Cond_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hI : ExecInvW W sX u)
    (c1 c2 : Bool) (k : SailM Unit)
    (hk : ∀ v, ExecInvW W sX v → v.regs = u.regs → StepOK (ExecW sX) Iw E (k v)) :
    StepOK (ExecW sX) Iw E
      ((do
        let w ← ((do pure ((← do pure ((← EL2Enabled ()) && c1)) && c2)) : SailM Bool)
        if w then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x07#8) else k) u) := by
  obtain ⟨s', hE, hI', hr'⟩ := el2_step_same hI
  simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hE]
  cases hEl : SimdAccess.el2At u.regs
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hk s' hI' hr'
  · simp only [Bool.true_and]
    cases (c1 && c2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hk s' hI' hr'
    · simp only [↓reduceIte]
      have hEl2S : SimdAccess.el2At sX.regs = true :=
        (el2At_eq_of_execInvW hI).symm.trans hEl
      have h7 : ((BitVec.toNat 0x07#8 : Nat) : Int) = 7 := rfl
      rw [h7]
      exact trap07_stepOK hTrap07 hI' EL2 7 (Or.inr rfl) (Or.inr ⟨rfl, hEl2S⟩)

theorem fpStep2_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hI : ExecInvW W sX u)
    (c2 : Bool) (k : SailM Unit)
    (hk : ∀ v, ExecInvW W sX v → v.regs = u.regs → StepOK (ExecW sX) Iw E (k v)) :
    StepOK (ExecW sX) Iw E
      ((do
        let w__26 ← ((do
          pure ((← do
            if (← EL2Enabled ()) then
              (do
                let w__23 ← readReg Register.HCR_EL2
                let w__24 ← readReg Register.HCR_EL2
                pure (((_get_HCR_EL2_Type_E2H w__23 +++ _get_HCR_EL2_Type_TGE w__24) == 0b11#2) :
                  Bool))
            else pure false) && c2)) : SailM Bool)
        if w__26 then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x07#8) else k) u) := by
  obtain ⟨s', hE, hI', hr'⟩ := el2_step_same hI
  simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hE]
  cases hEl : SimdAccess.el2At u.regs
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact hk s' hI' hr'
  · simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure]
    cases (((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s'.regs) +++
        _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s'.regs)) == 0b11#2) && c2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hk s' hI' hr'
    · simp only [↓reduceIte]
      have hEl2S : SimdAccess.el2At sX.regs = true :=
        (el2At_eq_of_execInvW hI).symm.trans hEl
      have h7 : ((BitVec.toNat 0x07#8 : Nat) : Int) = 7 := rfl
      rw [h7]
      exact trap07_stepOK hTrap07 hI' EL2 7 (Or.inr rfl) (Or.inr ⟨rfl, hEl2S⟩)

theorem fpStep1Trap_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hI : ExecInvW W sX u) (tge : BitVec 1) :
    StepOK (ExecW sX) Iw E
      ((do
        let w__21 ← ((do pure ((← EL2Enabled ()) && (tge == 1#1))) : SailM Bool)
        if w__21 then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x00#8)
        else AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x07#8)) u) := by
  obtain ⟨s', hE, hI', _⟩ := el2_step_same hI
  simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hE]
  cases hEl : SimdAccess.el2At u.regs
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h7 : ((BitVec.toNat 0x07#8 : Nat) : Int) = 7 := rfl
    rw [h7]
    exact trap07_stepOK hTrap07 hI' EL1 7 (Or.inr rfl) (Or.inl rfl)
  · simp only [Bool.true_and]
    cases (tge == 1#1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h7 : ((BitVec.toNat 0x07#8 : Nat) : Int) = 7 := rfl
      rw [h7]
      exact trap07_stepOK hTrap07 hI' EL1 7 (Or.inr rfl) (Or.inl rfl)
    · simp only [↓reduceIte]
      have hEl2S : SimdAccess.el2At sX.regs = true :=
        (el2At_eq_of_execInvW hI).symm.trans hEl
      have h0 : ((BitVec.toNat 0x00#8 : Nat) : Int) = 0 := rfl
      rw [h0]
      exact trap07_stepOK hTrap07 hI' EL2 0 (Or.inl rfl) (Or.inr ⟨rfl, hEl2S⟩)

theorem fpGateRaw_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (pass : SailM Unit)
    (hPass : ∀ v, ExecInvW W sX v → StepOK (ExecW sX) Iw E (pass v)) :
    StepOK (ExecW sX) Iw E (fpGateRaw pass u) := by
  have hel0 : u.regs.PSTATE.EL = EL0 := hI.1.1.1.1.user.el0
  obtain ⟨s1, hE1, hI1, hr1⟩ := el2_step_same hI
  unfold fpGateRaw
  refine stepOK_bind_ok (show readReg Register.PSTATE u = .ok u.regs.PSTATE u from rfl) ?_
  refine stepOK_bind_ok (Exception.edscr_read_run u) ?_
  refine stepOK_bind_ok (show readReg Register.CPTR_EL3 u = .ok _ u from rfl) ?_
  refine stepOK_bind_ok (show readReg Register.CPACR_EL1 u = .ok _ u from rfl) ?_
  refine stepOK_bind_ok (show readReg Register.HCR_EL2 u = .ok _ u from rfl) ?_
  refine stepOK_bind_ok (show readReg Register.CPTR_EL2 u = .ok _ u from rfl) ?_
  refine stepOK_bind_ok (show readReg Register.HCR_EL2 u = .ok _ u from rfl) ?_
  refine stepOK_bind_ok (show readReg Register.CPTR_EL2 u = .ok _ u from rfl) ?_
  simp only [hel0, beq_self_eq_true, ↓reduceIte]
  have hW14 : ((do
      pure ((← do
        if ((← do
          pure ((← do
            if (← Halted ()) then HaveEL EL3 else pure false) &&
            (_get_EDSCR_Type_SDD (Exception.edscrB u.regs) == 1#1))) : Bool) then
          __IMPDEF_boolean "EL3 trap priority when SDD == '1'"
        else pure false) && (_get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get u.regs) == 1#1))) :
      SailM Bool) u = .ok false u := by
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, halted_false_of_execInvW hI,
      Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  refine stepOK_bind_ok hW14 ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hC1 : ∃ b, ((do
      pure ((← do
        let w__18 ← ((do
          if (← EL2Enabled ()) then
            (do
              let w__16 ← readReg Register.HCR_EL2
              let w__17 ← readReg Register.HCR_EL2
              pure (((_get_HCR_EL2_Type_E2H w__16 +++ _get_HCR_EL2_Type_TGE w__17) == 0b11#2) :
                Bool))
          else pure false) : SailM Bool)
        pure (!w__18)) && (_get_CPACR_EL1_Type_FPEN (Register.CPACR_EL1.get u.regs) != 0b11#2))) :
      SailM Bool) u = .ok b s1 := by
    simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hE1]
    cases SimdAccess.el2At u.regs <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
        PreSail.readReg_apply, pure, EStateM.pure]
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ := hC1
  refine stepOK_bind_ok hb1 ?_
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine fpStep2_stepOK hTrap07 hI1 _ _ fun s2 hI2 hr2 => ?_
    refine fpStepEl2Cond_stepOK hTrap07 hI2 _ _ _ fun s3 hI3 hr3 => ?_
    refine fpStepEl2Cond_stepOK hTrap07 hI3 _ _ _ fun s4 hI4 hr4 => ?_
    have hEq4 : s4.regs = u.regs := hr4.trans (hr3.trans (hr2.trans hr1))
    rw [← hEq4]
    exact fpStep5_stepOK hEl3 hI4 _ pass hPass
  · simp only [↓reduceIte]
    exact fpStep1Trap_stepOK hTrap07 hI1 _

end FpSteps

private theorem halted_false_of_execInvW [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    Halted () u = .ok false u := by
  exact FpSteps.halted_false_of_execInvW hI

private theorem trap07_stepOK {W : Footprint} {sX v : State} {E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hIv : ExecInvW W sX v) (target : BitVec 2) (ec : Int)
    (hec : ec = 0 ∨ ec = 7)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) :
    StepOK (ExecW sX) (ExecW sX) E (AArch64_SystemAccessTrap target ec v) := by
  exact FpSteps.trap07_stepOK hTrap07 hIv target ec hec hT

private theorem el2_step_same [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    ∃ s', EL2Enabled () u = .ok (SimdAccess.el2At u.regs) s' ∧
      ExecInvW W sX s' ∧ s'.regs = u.regs := by
  exact FpSteps.el2_step_same hI

private theorem fpStep5_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hEl3 : FpEl3OK W sX E) (hI : ExecInvW W sX u)
    (sdd : BitVec 1) (pass : SailM Unit)
    (hPass : ∀ v, ExecInvW W sX v → StepOK (ExecW sX) (ExecW sX) E (pass v)) :
    StepOK (ExecW sX) (ExecW sX) E
      ((do
        let w__34 ← ((do
          pure ((← HaveEL EL3) && (_get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get u.regs) == 1#1))) :
          SailM Bool)
        if w__34 then
          (do
            let w__36 ← ((do pure ((← Halted ()) && (sdd == 1#1))) : SailM Bool)
            if w__36 then sailThrow (exception.Error_Undefined ())
            else AArch64_SystemAccessTrap EL3 (BitVec.toNat 0x07#8))
        else pass) u) := by
  exact FpSteps.fpStep5_stepOK hEl3 hI sdd pass hPass

private theorem fpStepEl2Cond_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hI : ExecInvW W sX u)
    (c1 c2 : Bool) (k : SailM Unit)
    (hk : ∀ v, ExecInvW W sX v → v.regs = u.regs → StepOK (ExecW sX) (ExecW sX) E (k v)) :
    StepOK (ExecW sX) (ExecW sX) E
      ((do
        let w ← ((do pure ((← do pure ((← EL2Enabled ()) && c1)) && c2)) : SailM Bool)
        if w then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x07#8) else k) u) := by
  exact FpSteps.fpStepEl2Cond_stepOK hTrap07 hI c1 c2 k hk

private theorem fpStep2_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hI : ExecInvW W sX u)
    (c2 : Bool) (k : SailM Unit)
    (hk : ∀ v, ExecInvW W sX v → v.regs = u.regs → StepOK (ExecW sX) (ExecW sX) E (k v)) :
    StepOK (ExecW sX) (ExecW sX) E
      ((do
        let w__26 ← ((do
          pure ((← do
            if (← EL2Enabled ()) then
              (do
                let w__23 ← readReg Register.HCR_EL2
                let w__24 ← readReg Register.HCR_EL2
                pure (((_get_HCR_EL2_Type_E2H w__23 +++ _get_HCR_EL2_Type_TGE w__24) == 0b11#2) :
                  Bool))
            else pure false) && c2)) : SailM Bool)
        if w__26 then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x07#8) else k) u) := by
  exact FpSteps.fpStep2_stepOK hTrap07 hI c2 k hk

private theorem fpStep1Trap_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hI : ExecInvW W sX u) (tge : BitVec 1) :
    StepOK (ExecW sX) (ExecW sX) E
      ((do
        let w__21 ← ((do pure ((← EL2Enabled ()) && (tge == 1#1))) : SailM Bool)
        if w__21 then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x00#8)
        else AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x07#8)) u) := by
  exact FpSteps.fpStep1Trap_stepOK hTrap07 hI tge

theorem fpGateRaw_stepOK [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hTrap07 : Trap07OK W sX E) (hEl3 : FpEl3OK W sX E)
    (hI : ExecInvW W sX u) (pass : SailM Unit)
    (hPass : ∀ v, ExecInvW W sX v → StepOK (ExecW sX) (ExecW sX) E (pass v)) :
    StepOK (ExecW sX) (ExecW sX) E (fpGateRaw pass u) := by
  exact FpSteps.fpGateRaw_stepOK hTrap07 hEl3 hI pass hPass

end IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
