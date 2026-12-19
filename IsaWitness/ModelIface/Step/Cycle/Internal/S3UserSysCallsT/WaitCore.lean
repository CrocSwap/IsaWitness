/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserWaitEntry
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.Base
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException

@[expose] public noncomputable section
/-! # S3 UserSysCallsT: Plain WFE/WFI Core Helpers (D1059) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3TimedWait

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

def wfxTypePlain (event : Bool) : WFxType :=
  if event then .WFxType_WFE else .WFxType_WFI

def wfeFinishP (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
  let w__23 ← (( do
    if (trap : Bool) then
      (do let w__22 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__22.EL != EL3) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__23 : Bool) then
    (do
      let w__24 ← (( do (WFETrapDelay target_el) ) : SailM (Bool × Int) )
      let (tup__0, tup__1) := (w__24 : (Bool × Int))
      let delay_enabled : Bool := tup__0
      let delay : Int := tup__1
      let delay : Int := delay
      let w__25 ← (( do (WaitForEventUntilDelay delay_enabled delay) ) : SailM Bool )
      if ((! w__25) : Bool) then
        (do (AArch64_WFxTrap .WFxType_WFE target_el))
      else (pure (())))
  else (do (WaitForEvent timeout))

def wfeStepEl3P (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
  let w__19 ← (( do
    if ((← do
         if (((! trap) : Bool) : Bool) then (do (HaveEL EL3)) else (pure false)) : Bool) then
      (do let w__18 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__18.EL != EL3) : Bool))))
    else (pure false) ) : SailM Bool )
  let (target_el, trap) ← (( do
    if (w__19 : Bool) then
      (do
        let w__20 ← (( do (HaveTWEDExt ()) ) : SailM Bool )
        if (w__20 : Bool) then
          (do
            let w__21 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
            let trap := (((_get_SCR_EL3_Type_TWE w__21) == 1#1) : Bool)
            let target_el : (BitVec 2) := EL3
            (pure ((target_el, trap))))
        else
          (do (AArch64_CheckForWFxTrap EL3 .WFxType_WFE)
              (pure ((target_el, trap)))))
    else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
  wfeFinishP timeout target_el trap

def wfeStepEl2P (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
  let w__13 ← (( do
    if ((← do
         if ((← do
              if (((! trap) : Bool) : Bool) then
                (do
                  if ((← do
                       let w__6 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                       (pure (((w__6.EL == EL0) : Bool)))) : Bool)
                  then (pure true)
                  else
                    (do
                      let w__7 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                      (pure (((w__7.EL == EL1) : Bool)))))
              else (pure false)) : Bool) then (do (EL2Enabled ())) else (pure false)) : Bool) then
      (do let w__12 ← (( do (IsInHost ()) ) : SailM Bool )
          (pure (((! w__12) : Bool))))
    else (pure false) ) : SailM Bool )
  let (target_el, trap) ← (( do
    if (w__13 : Bool) then
      (do
        let w__14 ← (( do (HaveTWEDExt ()) ) : SailM Bool )
        if (w__14 : Bool) then
          (do
            let w__15 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
            let trap := (((_get_HCR_EL2_Type_TWE w__15) == 1#1) : Bool)
            let target_el : (BitVec 2) := EL2
            (pure ((target_el, trap))))
        else
          (do (AArch64_CheckForWFxTrap EL2 .WFxType_WFE)
              (pure ((target_el, trap)))))
    else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
  wfeStepEl3P timeout target_el trap

def wfeTailPlain (timeout : Int) (seed : BitVec 2) : SailM Unit := do
  let target_el := seed
  let trap : Bool := false
  let w__4 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  let (target_el, trap) ← (( do
    if ((w__4.EL == EL0) : Bool) then
      (do
        let w__5 ← (( do (HaveTWEDExt ()) ) : SailM Bool )
        if (w__5 : Bool) then
          (do
            let sctlr ← (( do (SCTLR_read__1 ()) ) : SailM SCTLRType )
            let trap : Bool := ((_get_SCTLRType_nTWE sctlr) == 0#1)
            let target_el : (BitVec 2) := EL1
            (pure ((target_el, trap))))
        else
          (do (AArch64_CheckForWFxTrap EL1 .WFxType_WFE)
              (pure ((target_el, trap)))))
    else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
  wfeStepEl2P timeout target_el trap

def wfiStepEl3P (timeout : Int) : SailM Unit := do
  let w__18 ← (( do
    if ((← do (HaveEL EL3)) : Bool) then
      (do let w__17 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__17.EL != EL3) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__18 : Bool) then (do (AArch64_CheckForWFxTrap EL3 .WFxType_WFI)) else (pure (()))
  (WaitForInterrupt timeout)

def wfiTailPlain (timeout : Int) : SailM Unit := do
  let w__8 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  if ((w__8.EL == EL0) : Bool) then
    (do (AArch64_CheckForWFxTrap EL1 .WFxType_WFI))
  else (pure (()))
  let w__15 ← (( do
    if ((← do
         if ((← do
              if ((← do
                   let w__9 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                   (pure (((w__9.EL == EL0) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__10 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                  (pure (((w__10.EL == EL1) : Bool))))) : Bool)
         then (do (EL2Enabled ())) else (pure false)) : Bool) then
      (do let w__14 ← (( do (IsInHost ()) ) : SailM Bool )
          (pure (((! w__14) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__15 : Bool) then
    (do (AArch64_CheckForWFxTrap EL2 .WFxType_WFI))
  else (pure (()))
  wfiStepEl3P timeout

/-! ## `StepOK` bind helpers & `EndOfInstruction` -/


theorem stepOK_is_mono {α : Type} {A B Iw E : State → Prop}
    (hAB : ∀ t, A t → B t) {r : EStateM.Result (Sail.Error exception) State α}
    (h : StepOK A Iw E r) : StepOK B Iw E r := by
  cases r with
  | ok a t => exact hAB t h
  | error e t => cases e <;> exact h

theorem endOfInstruction_stepOK_w [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hI : ExecInvW W sX u) (hE : ∀ t, ExecInvW W sX t → E t) :
    StepOK (ExecW sX) Iw E (EndOfInstruction () u) :=
  stepOK_is_mono (fun _ h => h.1.1) (endOfInstruction_stepOK hI hE)

theorem waitForEvent_execW [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (hI : ExecW sX u) (timeout : Int) :
    ∃ t, WaitForEvent timeout u = .ok () t ∧ ExecW sX t := by
  obtain ⟨poll, hPoll⟩ : ∃ b, LocalTimeoutEvent timeout u = .ok b (bumpState 8 u) := ⟨_, rfl⟩
  have hStep : ∀ (v : State), ExecW sX v →
      ExecW sX
        { { v with regs := Register.IsWFEsleep.set true v.regs } with
          regs := Register._DormantCtlReg.set
            (Sail.BitVec.updateSubrange
              (Register._DormantCtlReg.get (Register.IsWFEsleep.set true v.regs)) 10 10 1#1)
            (Register.IsWFEsleep.set true v.regs) } := fun v hv =>
    execW_set_dormant (fun x => Sail.BitVec.updateSubrange x 10 10 1#1)
      (execW_set_isWFEsleep true hv)
  cases hEv : (Register.EventRegister.get u.regs == 1#1) <;>
    cases hFt : featureAt u.regs .FEAT_WFxT <;> cases poll <;>
    simp only [WaitForEvent, IsEventRegisterSet, HaveFeatWFxT, feature_run, hEv, hFt, hPoll,
      PreSail.readReg_apply, PreSail.writeReg_apply, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, EnterLowPowerState]
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals first
    | exact hI
    | exact execW_of_same hI rfl rfl rfl
    | exact hStep u hI
    | exact hStep (bumpState 8 u) (execW_of_same hI rfl rfl rfl)

theorem waitForInterrupt_execW [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (hI : ExecW sX u) (timeout : Int) :
    ∃ t, WaitForInterrupt timeout u = .ok () t ∧ ExecW sX t := by
  obtain ⟨poll, hPoll⟩ : ∃ b, LocalTimeoutEvent timeout u = .ok b (bumpState 8 u) := ⟨_, rfl⟩
  have hStep : ∀ (v : State), ExecW sX v →
      ExecW sX
        { { v with regs := Register.IsWFIsleep.set true v.regs } with
          regs := Register._DormantCtlReg.set
            (Sail.BitVec.updateSubrange
              (Register._DormantCtlReg.get (Register.IsWFIsleep.set true v.regs)) 0 0 1#1)
            (Register.IsWFIsleep.set true v.regs) } := fun v hv =>
    execW_set_dormant (fun x => Sail.BitVec.updateSubrange x 0 0 1#1)
      (execW_set_isWFIsleep true hv)
  cases hFt : featureAt u.regs .FEAT_WFxT <;> cases poll <;>
    simp only [WaitForInterrupt, HaveFeatWFxT, feature_run, hFt, hPoll,
      PreSail.readReg_apply, PreSail.writeReg_apply, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, EnterLowPowerState]
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals first
    | exact hI
    | exact execW_of_same hI rfl rfl rfl
    | exact hStep u hI
    | exact hStep (bumpState 8 u) (execW_of_same hI rfl rfl rfl)

variable [IsaWitness.ModelIface.Step.StepFacts]
private theorem thisInstrAddr_run (s : State) :
    ThisInstrAddr 64 s = .ok s.regs._PC s := by
  unfold ThisInstrAddr
  have hass : ArmFull.assert true "sail-inputs/03-v8_base.sail:7754.45-7754.46" s = .ok () s := rfl
  simp only [show (64 == 64) = true from rfl, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.readReg_apply, hass]
  congr 1
  change BitVec.castWidth (BitVec.extractLsb 63 0 s.regs._PC) = s.regs._PC
  ext i hi
  simp [BitVec.castWidth, BitVec.getLsbD_eq_getElem hi]

theorem wfxTrapPlain_handoff (event : Bool) (target : BitVec 2) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hNo32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (higher : target ≠ EL0) :
    Lead (AArch64_WFxTrap (wfxTypePlain event) target) s (fun action => ∃ record el,
      ((el = EL2 ∧ el2At s.regs = true) ∨ el = target) ∧
      record.exceptype = .Exception_WFxTrap ∧ record.ipavalid = false ∧ record.pavalid = false ∧
      action = AArch64_TakeException el record s.regs._PC 0) := by
  have recordRun : ∃ record u, ExceptionSyndrome .Exception_WFxTrap s = .ok record u ∧
      Drive.Same s u ∧ record.exceptype = .Exception_WFxTrap ∧
      record.ipavalid = false ∧ record.pavalid = false :=
    ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨record, u, syndrome, same, kind, noIpa, noPa⟩ := recordRun
  let t := bumpState 726 (bumpState 725 u)
  obtain ⟨c, cOut⟩ := undef_pure (.bits 4) trivial (nextLabel 725 u) (bumpState 725 u)
  obtain ⟨synd, syndOut⟩ := undef_pure (.bits 5) trivial (nextLabel 726 (bumpState 725 u)) t
  have cRaw : undefined_bitvector_at (nextLabel 725 u) 4 (bumpState 725 u) =
      .ok c (bumpState 725 u) := cOut
  have syndRaw : undefined_bitvector_at (nextLabel 726 (bumpState 725 u)) 5 t = .ok synd t :=
    syndOut
  let condition := Sail.BitVec.updateSubrange (BitVec.update synd 4 (Bit 1#1)) 3 0 0b1110#4
  have tRegs : t.regs = s.regs := same.1
  have conditionOut : ConditionSyndrome () u = .ok condition t := by
    have a64 := usingAArch32_run t (tRegs.symm ▸ ha64) (tRegs.symm ▸ haa64)
    have tDef : bumpState 726 (bumpState 725 u) = t := rfl
    simp only [ConditionSyndrome, Bind.bind, EStateM.bind, occLabel_run, cRaw, tDef,
      syndRaw, a64, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, condition]
  let r0 := { record with syndrome := Sail.BitVec.updateSubrange record.syndrome 24 20 condition }
  let reported := { r0 with syndrome :=
    Sail.BitVec.updateSubrange r0.syndrome 1 0 (if event then 0b01#2 else 0b00#2) }
  have limit : (target.toNat >b (0#2 : BitVec 2).toNat) = true := by
    have nz : target.toNat ≠ 0 := fun h => higher (BitVec.eq_of_toNat_eq h)
    change decide (0 < target.toNat) = true
    exact decide_eq_true (Nat.pos_of_ne_zero nz)
  have tgeDef (v : State) : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get v.regs) == 1#1) =
      hcrTge v.regs := rfl
  have baseSame : Drive.Same s t := same
  let route := target == EL1
  let before := if route then BtiStep.bumpsState (el2Sites s.regs) t else t
  let el := if route && el2At s.regs && hcrTge s.regs then EL2 else target
  have allowed : (el = EL2 ∧ el2At s.regs = true) ∨ el = target := by
    by_cases redirected : (route && el2At s.regs && hcrTge s.regs) = true
    · have both := redirected
      simp only [Bool.and_eq_true] at both
      exact .inl ⟨ite_eq_left redirected, both.1.2⟩
    · exact .inr (ite_eq_right redirected)
  have frame : Drive.Same s before := by
    cases p : route
    · simpa only [before, p, Bool.false_eq_true, ↓reduceIte] using baseSame
    · have bumped := bumpsState_same (el2Sites s.regs) t
      have joined : Drive.Same s (BtiStep.bumpsState (el2Sites s.regs) t) :=
        ⟨bumped.1.trans same.1, bumped.2.1.trans same.2.1, bumped.2.2.1.trans same.2.2.1,
          bumped.2.2.2.trans same.2.2.2⟩
      simpa only [before, p, ↓reduceIte] using joined
  refine ⟨_, before, ⟨reported, el, allowed, kind, noIpa, noPa, rfl⟩, frame, ?_⟩
  have query := el2Query_run t (tRegs.symm ▸ hNo32) (tRegs.symm ▸ haa64)
  change EL2Enabled () t = .ok (el2At t.regs) (BtiStep.bumpsState (el2Sites t.regs) t) at query
  rw [tRegs] at query
  have assertOK : (BitVec.toNat target >b BitVec.toNat (Register.PSTATE.get s.regs).EL) = true := by
    change (BitVec.toNat target >b BitVec.toNat s.regs.PSTATE.EL) = true
    rw [hel0]; exact limit
  have pc := thisInstrAddr_run s
  cases ev : event <;> cases routed : target == EL1 <;>
    cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs <;>
    simp only [AArch64_WFxTrap, wfxTypePlain, ev, Bind.bind, EStateM.bind, PreSail.readReg_apply,
      assertOK, ArmFull.assert, PreSail.assert, pc, syndrome, conditionOut,
      routed, query, enabled, tgeDef, BtiStep.bumpsState_regs, tRegs, tge,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte, pure, EStateM.pure,
      reported, r0, el, before, route] <;> rfl

theorem wfxTrap12_entry (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hI : ExecInvW W sX u) (hDone12 : WaitEntryDone W sX E)
    (event : Bool) {target : BitVec 2}
    (hTarget : target = EL1 ∨ (target = EL2 ∧ el2At u.regs = true)) :
    ∃ final, AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) target u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ E final := by
  have hHigher : target ≠ EL0 := by rcases hTarget with rfl | ⟨rfl, _⟩ <;> decide
  have ⟨⟨⟨hCER, hEF, _, _, _, _⟩, _⟩, _⟩ := hI
  have hNoRme : featureAt u.regs .FEAT_RME = false := hEF.1.1.2.2.2.2.1
  have hNoBrbe : featureAt u.regs .FEAT_BRBE = false := hEF.1.1.2.2.2.2.2.2.1
  obtain ⟨action, before, ⟨rec, el, hAllowed, hKind, _, hNoPa, rfl⟩, same, hEq⟩ :=
    wfxTrapPlain_handoff event target u hCER.1.user.el0 hCER.1.user.aarch64
      hCER.1.user.noAArch32Above hCER.1.user.aa64el0 hHigher
  have ht12 : el = 1#2 ∨ (el = 2#2 ∧ el2At u.regs = true) := by
    rcases hAllowed with ⟨rfl, hen⟩ | rfl
    · exact .inr ⟨rfl, hen⟩
    · exact hTarget
  have hel12 : el = 1#2 ∨ el = 2#2 := ht12.elim Or.inl (fun h2 => Or.inr h2.1)
  have hEl2 : el = EL2 → el2At u.regs = true := fun h2 => by
    rcases ht12 with h1 | ⟨_, hen⟩
    · rw [h1] at h2; cases h2
    · exact hen
  have hCtx : Iesb.EntryCtx el before :=
    entryCtx_of_regs hCER.1.user hCER.1.off hNoRme hEF.1.2.1 same.1 el ht12
  have hQuiet : CatchQuiet before := catchQuiet_of_off hCER.1.off same.1
  have hKindL : EntryLivenessKind rec.exceptype := by
    rw [hKind, entryLivenessKind_iff]; simp
  have hRecL : EntryLivenessRecord before.regs rec :=
    EntryLivenessRecord.intro hKindL
      (fun _ => by rw [same.1]; rw [hEF.2]; intro h; cases h) hNoPa
  obtain ⟨final, hTaken⟩ := takeException_el0_taken el rec u.regs._PC 0 before hCtx hQuiet
    (same.1 ▸ hCER.1.user.el0) (same.1 ▸ hEF.1.1) hRecL
  have hObs := (takeException_observed el rec u.regs._PC 0 before hCtx hQuiet).2
    (.Error_ExceptionTaken ()) final hTaken
  have hEL : final.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hPs, _⟩ := hObs.2
    rw [hPs]; dsimp only; unfold entryPState
    simp only [apply_ite (fun p : ProcState => p.EL), ite_self]
  have hEdF : final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR := by
    have h1 := hEd el rec u.regs._PC 0 before final hel12 hCtx hQuiet (same.1 ▸ hNoBrbe) hTaken
    rwa [same.1] at h1
  exact ⟨final, hEq.trans hTaken,
    hDone12 hI hKind same.1 same.2.1 same.2.2.1 hel12 hEL hEl2 hObs.2 hEdF
          same hNoPa hTaken⟩

theorem wfxTrap3_entry (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hI : ExecInvW W sX u) (hDone12 : WaitEntryDone W sX E)
    (hEl3 : WfxEl3Callback W sX Iw E)
    (event : Bool) (h3 : hasEL3 u.regs = true)
    (htw : if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 1#1
           else _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) = 1#1) :
    StepOK (ExecInvW W sX) Iw E
      (AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) EL3 u) := by
  have ⟨⟨⟨hCER, hEF, _, _, _, _⟩, _⟩, _⟩ := hI
  have hNoRme : featureAt u.regs .FEAT_RME = false := hEF.1.1.2.2.2.2.1
  have hNoBrbe : featureAt u.regs .FEAT_BRBE = false := hEF.1.1.2.2.2.2.2.2.1
  obtain ⟨action, before, ⟨rec, el, hAllowed, hKind, _, hNoPa, rfl⟩, same, hEq⟩ :=
    wfxTrapPlain_handoff event EL3 u hCER.1.user.el0 hCER.1.user.aarch64
      hCER.1.user.noAArch32Above hCER.1.user.aa64el0 (by decide)
  change StepOK _ _ _ (AArch64_WFxTrap (wfxTypePlain event) EL3 u)
  rw [hEq]
  rcases hAllowed with ⟨rfl, hen⟩ | rfl
  · have hCtx : Iesb.EntryCtx EL2 before :=
      entryCtx_of_regs hCER.1.user hCER.1.off hNoRme hEF.1.2.1 same.1 EL2 (.inr ⟨rfl, hen⟩)
    have hQuiet : CatchQuiet before := catchQuiet_of_off hCER.1.off same.1
    have hKindL : EntryLivenessKind rec.exceptype := by
      rw [hKind, entryLivenessKind_iff]; simp
    have hRecL : EntryLivenessRecord before.regs rec :=
      EntryLivenessRecord.intro hKindL
        (fun _ => by rw [same.1]; rw [hEF.2]; intro h; cases h) hNoPa
    obtain ⟨final, hTaken⟩ := takeException_el0_taken EL2 rec u.regs._PC 0 before hCtx hQuiet
      (same.1 ▸ hCER.1.user.el0) (same.1 ▸ hEF.1.1) hRecL
    have hObs := (takeException_observed EL2 rec u.regs._PC 0 before hCtx hQuiet).2
      (.Error_ExceptionTaken ()) final hTaken
    have hEL : final.regs.PSTATE.EL = EL2 := by
      obtain ⟨q, d, _, _, _, hPs, _⟩ := hObs.2
      rw [hPs]; dsimp only; unfold entryPState
      simp only [apply_ite (fun p : ProcState => p.EL), ite_self]
    have hEdF : final.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR := by
      have h1 := hEd EL2 rec u.regs._PC 0 before final (.inr rfl) hCtx hQuiet
        (same.1 ▸ hNoBrbe) hTaken
      rwa [same.1] at h1
    rw [hTaken]
    exact ⟨by decide, by
      simpa [IsExceptionTaken] using
        hDone12 hI hKind same.1 same.2.1 same.2.2.1 (.inr rfl) hEL (fun _ => hen) hObs.2 hEdF
          same hNoPa hTaken⟩
  · have hIb : ExecInvW W sX before := execInvW_of_same hI same.1 same.2.1 same.2.2.1
    have hTwx : _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get before.regs) = 1#1 ∨
        _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get before.regs) = 1#1 := by
      rw [same.1]; cases event
      · exact Or.inr htw
      · exact Or.inl htw
    have h3b : hasEL3 before.regs = true := by
      rw [same.1]; exact h3
    have hPc : before.regs._PC = u.regs._PC := congrArg (fun r => r._PC) same.1
    rw [← hPc]
    exact hEl3 before rec hIb hKind h3b hTwx hNoPa

theorem wfxTrapPlain_noOk (event : Bool) (target : BitVec 2) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hNo32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (higher : target ≠ EL0) :
    ∀ a t', AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) target s ≠ .ok a t' :=
  by
  obtain ⟨_, before, ⟨rec, el, _, _, _, _, rfl⟩, _, hEq⟩ :=
    wfxTrapPlain_handoff event target s hel0 ha64 hNo32 haa64 higher
  intro a t' hOk
  change AArch64_WFxTrap (wfxTypePlain event) target s = .ok a t' at hOk
  rw [hEq] at hOk
  exact IsaWitness.Std.UserView.Decode.takeException_noOk el rec s.regs._PC 0 before a t' hOk

theorem checkWfxTrapPlain_run (event : Bool) (el : BitVec 2) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (hNo32 : noAArch32Above s.regs)
    (haa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (route : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)) :
    AArch64_CheckForWFxTrap el (wfxTypePlain event) s =
      let t := wfxTrapCheckState el s
      if wfxTrapControl event el s.regs then AArch64_WFxTrap (wfxTypePlain event) el t
      else .ok () t := by
  let t := bumpState 727 s
  obtain ⟨v, hv⟩ := undef_pure .bool trivial (nextLabel 727 s) t
  have draw : undefined_bool_at (nextLabel 727 s) () t = .ok v t := hv
  have bank := LdstKit.sctlr1_run t hel0 hNo32 haa64
  have available : haveEL s.regs el = true := by
    rcases route with rfl | ⟨rfl, en⟩ | ⟨rfl, yes⟩
    · rfl
    · rw [haveEL2_eq _ hNo32]; exact (Bool.and_eq_true_iff.mp en).1
    · rwa [haveEL3_eq _ hNo32]
  have tRegs : t.regs = s.regs := rfl
  have tDef : bumpState 727 s = t := rfl
  rcases route with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
  all_goals
    cases event <;> simp (config := {decide := true}) only [AArch64_CheckForWFxTrap,
      IsaWitness.Std.Regime.haveEL_run, available, ArmFull.assert, PreSail.assert,
      Bind.bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte, occLabel_run, tDef, draw,
      wfxTypePlain, wfxTrapCheckState, wfxTrapControl, bank, PreSail.readReg_apply, tRegs] <;>
    split <;> simp_all only [EStateM.pure]


theorem waitEntry_of_receipt {W : Footprint} {sX : State} {E : State → Prop}
    (h : WfxEl12Done W sX E) : WaitEntryDone W sX E :=
  fun hu kind hr hm ht el he en obs ed _ _ _ => h hu kind hr hm ht el he en obs ed

theorem wfxTrapPlain_el12_done (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hI : ExecInvW W sX u) (hDone12 : WfxEl12Done W sX E)
    (event : Bool) {target : BitVec 2}
    (hTarget : target = EL1 ∨ (target = EL2 ∧ el2At u.regs = true)) :
    ∃ final, AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) target u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ E final :=
  wfxTrap12_entry hEd hI (waitEntry_of_receipt hDone12) event hTarget

theorem wfxTrapPlain_el3_step (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hI : ExecInvW W sX u) (hDone12 : WfxEl12Done W sX E)
    (hEl3 : WfxEl3Callback W sX Iw E)
    (event : Bool) (h3 : hasEL3 u.regs = true)
    (htw : if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 1#1
           else _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) = 1#1) :
    StepOK (ExecInvW W sX) Iw E
      (AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) EL3 u) :=
  wfxTrap3_entry hEd hI (waitEntry_of_receipt hDone12) hEl3 event h3 htw

end IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
