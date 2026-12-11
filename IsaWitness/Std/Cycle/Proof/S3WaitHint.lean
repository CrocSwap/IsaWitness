/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.HintWaitOutcome
public import IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxTrapEntry
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxWait
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxInterrupt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.HintWaitOutcome
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Kit.LoadStore.Align
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Base.Draw

/-!
# S3: plain `WFE` / `WFI` hints (`Call.userSys (.hint .SystemHintOp_WFE / _WFI)`)

The plain hints run the same `Hint_WFE` / `Hint_WFI` bodies as the timed forms, with `WFxType_WFE` /
`WFxType_WFI` and a `2^64` local timeout. The wait-type-specific steps of `S3TimedWaitCall` are restated here for
those wait types; the wait-type-independent helpers are reused. Normal-end paths keep `ExecInvW W sX` (wait-state
writes inside `W`), the EL1 / EL2 trap paths produce `ExcTakenDone W sX`, and an early `EndOfInstruction ()` stays
at EL0.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

public section

private def wfxTypePlain (event : Bool) : WFxType :=
  if event then .WFxType_WFE else .WFxType_WFI

/-- **Named open premise (EL3 WFx trap).** With `SCR_EL3.TWE` (WFE) / `SCR_EL3.TWI` (WFI) set, the WFx trap to EL3
runs as an `EL3TrapsAt` call: `RunOK2` with taken end `ExcTakenDone` (the model consults `SCR_EL3` only when EL3 is implemented). Staged until `EL3TrapCall` admits the WFx route. -/
def WfxEl3Trap (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  ∀ (event : Bool) (t : IsaWitness.Std.State), ExecInvW W sX t → hasEL3 t.regs = true →
    (if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get t.regs)
      else _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get t.regs)) = 1#1 →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) EL3 t)

private theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by revert b; decide

private theorem hasEL3_of_execInvW {W : Footprint} {sX t : IsaWitness.Std.State} (h : ExecInvW W sX t) :
    hasEL3 t.regs = true := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 h).1).1
  exact (haveEL3_eq t.regs (execConfig_of_ready hExec hSync).noAArch32Above).symm.trans hExec.2.2.1

private theorem wfeTrapDelay_same3 (s : IsaWitness.Std.State) :
    ∃ de d t, WFETrapDelay EL3 s = .ok (de, d) t ∧ Drive.Same s t := by
  let a := bumpState 728 s
  let b := bumpState 729 a
  obtain ⟨v1, hv1⟩ := undef_pure .bool trivial (nextLabel 728 s) a
  obtain ⟨v2, hv2⟩ := undef_pure .int trivial (nextLabel 729 a) b
  have h1 : undefined_bool_at (nextLabel 728 s) () a = .ok v1 a := hv1
  have h2 : undefined_int_at (nextLabel 729 a) () b = .ok v2 b := hv2
  have aDef : bumpState 728 s = a := rfl
  have bDef : bumpState 729 a = b := rfl
  simp only [WFETrapDelay, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, h1, h2,
    show (EL3 == EL1) = false from rfl, show (EL3 == EL2) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, PreSail.readReg_apply, pure, EStateM.pure]
  exact ⟨_, _, _, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem wfxTrapTimed_handoffP (event : Bool) (target : BitVec 2) (s : IsaWitness.Std.State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (higher : target ≠ EL0) :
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
  have cRaw : undefined_bitvector_at (nextLabel 725 u) 4 (bumpState 725 u) = .ok c (bumpState 725 u) := cOut
  have syndRaw : undefined_bitvector_at (nextLabel 726 (bumpState 725 u)) 5 t = .ok synd t := syndOut
  let condition := Sail.BitVec.updateSubrange (BitVec.update synd 4 (Bit 1#1)) 3 0 0b1110#4
  have tRegs : t.regs = s.regs := same.1
  have conditionOut : ConditionSyndrome () u = .ok condition t := by
    have a64 := usingAArch32_run t (tRegs.symm ▸ cfg.aarch64) (tRegs.symm ▸ cfg.aa64el0)
    have tDef : bumpState 726 (bumpState 725 u) = t := rfl
    simp only [ConditionSyndrome, Bind.bind, EStateM.bind, occLabel_run, cRaw, tDef,
      syndRaw, a64, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, condition]
  let instr := Register.__ThisInstr.get s.regs
  let r0 := { record with syndrome := Sail.BitVec.updateSubrange record.syndrome 24 20 condition }
  let reported := { r0 with syndrome := Sail.BitVec.updateSubrange r0.syndrome 1 0 (if event then 0b01#2 else 0b00#2) }
  have limit : (target.toNat >b (0#2 : BitVec 2).toNat) = true := by
    have nz : target.toNat ≠ 0 := fun h => higher (BitVec.eq_of_toNat_eq h)
    change decide (0 < target.toNat) = true
    exact decide_eq_true (Nat.pos_of_ne_zero nz)
  have tgeDef (v : IsaWitness.Std.State) : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get v.regs) == 1#1) =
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
  have query := el2Query_run t (tRegs.symm ▸ cfg.noAArch32Above) (tRegs.symm ▸ cfg.aa64el0)
  change EL2Enabled () t = .ok (el2At t.regs) (BtiStep.bumpsState (el2Sites t.regs) t) at query
  rw [tRegs] at query
  have assertOK : (BitVec.toNat target >b BitVec.toNat (Register.PSTATE.get s.regs).EL) = true := by
    rw [pstate_get, cfg.el0]; exact limit
  have pc := thisInstrAddr_run s
  have hThisInstr : ThisInstr () t = .ok instr t := by
    unfold ThisInstr; simp only [PreSail.readReg_apply, tRegs, instr]
  cases ev : event <;> cases routed : target == EL1 <;>
    cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs <;>
    simp only [AArch64_WFxTrap, wfxTypePlain, ev, Bind.bind, EStateM.bind, PreSail.readReg_apply,
      assertOK, ArmFull.assert, PreSail.assert, pc, syndrome, conditionOut, hThisInstr,
      routed, query, enabled, tgeDef, BtiStep.bumpsState_regs, tRegs, tge,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte, pure, EStateM.pure,
      reported, r0, el, before, route] <;> rfl

/-- The WFx trap never returns normally: it ends in `AArch64_TakeException`. -/
private theorem wfxTrapP_noOk (event : Bool) (target : BitVec 2) (s : IsaWitness.Std.State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (higher : target ≠ EL0) (v : Unit) (f : IsaWitness.Std.State) :
    AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) target s ≠ .ok v f := by
  obtain ⟨_, before, ⟨rec, el, _, _, _, _, rfl⟩, _, hEq⟩ := wfxTrapTimed_handoffP event target s cfg higher
  intro h
  exact UserView.Decode.takeException_noOk el rec _ 0 before v f (hEq.symm.trans h)

private theorem wfxEl3_err {W : Footprint} {sX : IsaWitness.Std.State} (hEl3 : WfxEl3Trap W sX) (event : Bool)
    {t : IsaWitness.Std.State} (ht : ExecInvW W sX t) (h3 : hasEL3 t.regs = true)
    (htw : (if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get t.regs)
      else _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get t.regs)) = 1#1) :
    ∃ e final, AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) EL3 t = .error e final ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
        (.error e final : EStateM.Result (Sail.Error exception) IsaWitness.Std.State Unit) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 ht).1).1
  have hNo := wfxTrapP_noOk event EL3 t (execConfig_of_ready hExec hSync) (by decide)
  have hR := hEl3 event t ht h3 htw
  generalize AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) EL3 t = r at hR hNo
  cases r with
  | ok v f => exact absurd rfl (hNo v f)
  | error e f => exact ⟨e, f, rfl, hR⟩

private theorem runOK2_bind_errG {α β : Type} {Is Iw E : IsaWitness.Std.State → Prop}
    {m : SailM α} {k : α → SailM β} {s t : IsaWitness.Std.State} {e : Sail.Error exception}
    (hm : m s = .error e t) (he : RunOK2 Is Iw E (.error e t : EStateM.Result _ _ β)) :
    RunOK2 Is Iw E ((m >>= k) s) := by
  change RunOK2 Is Iw E (EStateM.bind m k s)
  rw [EStateM.bind, hm]; exact he

private theorem wfxTrapTimed_excTakenP {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (event : Bool) {target : BitVec 2} (hTarget : target = EL1 ∨ (target = EL2 ∧ el2At u.regs = true)) :
    ∃ final, AArch64_WFxTrap (if event then .WFxType_WFE else .WFxType_WFI) target u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ ExcTakenDone W sX final := by
  have hHigher : target ≠ EL0 := by
    rcases hTarget with rfl | ⟨rfl, _⟩ <;> decide
  obtain ⟨hExec, ⟨hSync, hA64Enc⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  obtain ⟨action, before, ⟨rec, el, hAllowed, hKind, _, hNoPa, rfl⟩, same, hEq⟩ :=
    wfxTrapTimed_handoffP event target u cfg hHigher
  have hLevels : el = 1#2 ∨ el = 2#2 := by
    rcases hAllowed with ⟨rfl, _⟩ | rfl
    · exact .inr rfl
    · rcases hTarget with rfl | ⟨rfl, _⟩
      · exact .inl rfl
      · exact .inr rfl
  have hEl2 : el = 2#2 → (el2Enabled u).1 = true := by
    intro h2
    rcases hAllowed with ⟨_, hen⟩ | rfl
    · exact el2Enabled_of_el2At hExec.1.user hen
    · rcases hTarget with h1 | ⟨_, hen⟩
      · rw [h1] at h2; cases h2
      · exact el2Enabled_of_el2At hExec.1.user hen
  have hEncNe : u.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [thisInstrA64_iff.1 hA64Enc]; intro h; cases h
  have hKindLive : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact Or.inl (by simp [EntryReportKind])
  have hNoFarC : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
    rw [hKind]; rfl
  have hNoFar : Exception.reportsFar rec.exceptype = false := by
    rw [hKind]; rfl
  obtain ⟨final, hTake, hEp, hRec, _, hEdscr⟩ :=
    taken_of_handoff_edscr u before el rec u.regs._PC 0 hExec hSync hEncNe same hLevels hEl2
      hKindLive hNoPa hNoFarC
  exact ⟨final, hEq.trans hTake, excTakenDone_of_receipt hW ha64 hI hLevels hEp hNoFar hRec hEdscr⟩

private theorem checkWfxTrapTimed_runP (event : Bool) (el : BitVec 2) (s : IsaWitness.Std.State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (route : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)) :
    AArch64_CheckForWFxTrap el (wfxTypePlain event) s =
      let t := wfxTrapCheckState el s
      if wfxTrapControl event el s.regs then AArch64_WFxTrap (wfxTypePlain event) el t else .ok () t := by
  let t := bumpState 727 s
  obtain ⟨v, hv⟩ := undef_pure .bool trivial (nextLabel 727 s) t
  have draw : undefined_bool_at (nextLabel 727 s) () t = .ok v t := hv
  have bank := LdstKit.sctlr1_run t cfg.el0 cfg.noAArch32Above cfg.aa64el0
  have available : haveEL s.regs el = true := by
    rcases route with rfl | ⟨rfl, en⟩ | ⟨rfl, yes⟩
    · rfl
    · rw [haveEL2_eq _ cfg.noAArch32Above]
      exact (Bool.and_eq_true_iff.mp en).1
    · rwa [haveEL3_eq _ cfg.noAArch32Above]
  have tRegs : t.regs = s.regs := rfl
  have tDef : bumpState 727 s = t := rfl
  rcases route with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
  all_goals
    cases event <;> simp (config := {decide := true}) only [AArch64_CheckForWFxTrap, IsaWitness.Std.Regime.haveEL_run,
      available, ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, pure, EStateM.pure,
      ↓reduceIte, occLabel_run, tDef, draw, wfxTypePlain, wfxTrapCheckState,
      wfxTrapControl, bank, PreSail.readReg_apply, tRegs] <;> split <;> simp_all only [↓reduceIte, EStateM.pure]

private def wfeFinishP (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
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

private def wfeStepEl3P (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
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

private def wfeStepEl2P (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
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

private def wfeTailTimedP (timeout : Int) (seed : BitVec 2) : SailM Unit := do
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

private theorem wfeFinish_runOK2P {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) (hEl3 : WfxEl3Trap W sX) (timeout : Int)
    (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true) ∨
      (tel = EL3 ∧ _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 1#1)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeFinishP timeout tel tr u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeFinishP
  cases tr
  · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, ht, hIt⟩ := waitForEvent_execInvW hWd hWait hI timeout
    rw [ht]; exact (runOK2_ok () t).2 hIt
  · have hw23 : (if true = true then (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine runOK2_bind_ok hw23 ?_
    simp only [↓reduceIte]
    obtain ⟨de, d, q1, hDel, hSame1⟩ : ∃ de d q1, WFETrapDelay tel u = .ok (de, d) q1 ∧ Drive.Same u q1 := by
      rcases hTel rfl with h1 | h2 | ⟨rfl, _⟩
      · exact wfeTrapDelay_same u cfg (Or.inl h1)
      · exact wfeTrapDelay_same u cfg (Or.inr h2)
      · exact wfeTrapDelay_same3 u
    refine runOK2_bind_ok hDel ?_
    obtain ⟨w25, hWait25⟩ : ∃ b, WaitForEventUntilDelay de d q1 = .ok b (bumpState 8 q1) := ⟨_, rfl⟩
    refine runOK2_bind_ok hWait25 ?_
    have hIq2 : ExecInvW W sX (bumpState 8 q1) :=
      execInvW_of_same hI hSame1.1 hSame1.2.1 hSame1.2.2.1
    cases w25
    · simp only [Bool.not_false, ↓reduceIte]
      have hQ : (bumpState 8 q1).regs = u.regs := hSame1.1
      obtain ⟨e, final, hTrap, hR⟩ : ∃ e final, AArch64_WFxTrap (if true then .WFxType_WFE else .WFxType_WFI) tel
          (bumpState 8 q1) = .error e final ∧ RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
            (.error e final : EStateM.Result (Sail.Error exception) IsaWitness.Std.State Unit) := by
        rcases hTel rfl with h1 | h2 | ⟨rfl, hTwe⟩
        · obtain ⟨f, h, hd⟩ := wfxTrapTimed_excTakenP hW ha64 hIq2 true (Or.inl h1)
          exact ⟨_, f, h, (runOK2_user _ f).2 ⟨by simp [AllowedExc, IsExceptionTaken],
            by simpa [IsExceptionTaken] using hd⟩⟩
        · obtain ⟨f, h, hd⟩ := wfxTrapTimed_excTakenP hW ha64 hIq2 true (Or.inr ⟨h2.1, by rw [hQ]; exact h2.2⟩)
          exact ⟨_, f, h, (runOK2_user _ f).2 ⟨by simp [AllowedExc, IsExceptionTaken],
            by simpa [IsExceptionTaken] using hd⟩⟩
        · exact wfxEl3_err hEl3 true hIq2 (hasEL3_of_execInvW hIq2) (by simp only [ite_true]; rw [hQ]; exact hTwe)
      simp only [ite_true] at hTrap; rw [hTrap]
      exact runOK2_weaken_taken (fun _ hd => by unfold TimedWaitTaken; exact Or.inr hd) hR
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
      exact (runOK2_ok () _).2 hIq2

private theorem wfeStepEl3_runOK2P {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX)
    (timeout : Int) (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeStepEl3P timeout tel tr u) := by
  rcases bit1_cases (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs)) with hNoEl3 | hTwe1
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hNoEl3B : (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) == 1#1) = false := by
      rw [hNoEl3]; rfl
    unfold wfeStepEl3P
    cases tr
    · have hQEL3 : HaveEL EL3 u = .ok true u := by
        rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
      have hw19 : (do
          if ((← do if (!false : Bool) then HaveEL EL3 else pure false) : Bool) then
            (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
          else pure false) u = .ok true u := by
        change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
        simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
          show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
      refine runOK2_bind_ok hw19 ?_
      cases hTw : featureAt u.regs .FEAT_TWED
      · have hC3 := checkWfxTrapTimed_runP true EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
        have hT3 : wfxTrapControl true EL3 u.regs = false := by
          simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
            show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hNoEl3B]
        have hC3ok : AArch64_CheckForWFxTrap EL3 .WFxType_WFE u = .ok () (wfxTrapCheckState EL3 u) := by
          simpa [wfxTypePlain, hT3] using hC3
        have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFE; pure (tel, false)))
            else pure (tel, false)) u = .ok (tel, false) (wfxTrapCheckState EL3 u) := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            Bool.false_eq_true, hC3ok, pure, EStateM.pure]
        refine runOK2_bind_ok hStep ?_
        have hS3 := wfxTrapCheckState_same EL3 u
        exact wfeFinish_runOK2P hW hWd hWait ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1) hEl3
          timeout tel false (fun h => by cases h)
      · have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFE; pure (tel, false)))
            else pure (tel, false)) u = .ok (EL3, false) u := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            PreSail.readReg_apply, hNoEl3B, pure, EStateM.pure]
        refine runOK2_bind_ok hStep ?_
        exact wfeFinish_runOK2P hW hWd hWait ha64 hI hEl3 timeout EL3 false (fun h => by cases h)
    · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
      refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
      exact wfeFinish_runOK2P hW hWd hWait ha64 hI hEl3 timeout tel true
        (fun h => (hTel h).elim Or.inl (fun h2 => Or.inr (Or.inl h2)))
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hTwe1B : (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) == 1#1) = true := by
      rw [hTwe1]; rfl
    unfold wfeStepEl3P
    cases tr
    · have hQEL3 : HaveEL EL3 u = .ok true u := by
        rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
      have hw19 : (do
          if ((← do if (!false : Bool) then HaveEL EL3 else pure false) : Bool) then
            (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
          else pure false) u = .ok true u := by
        change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
        simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
          show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
      refine runOK2_bind_ok hw19 ?_
      cases hTw : featureAt u.regs .FEAT_TWED
      · have hC3 := checkWfxTrapTimed_runP true EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
        have hT3 : wfxTrapControl true EL3 u.regs = true := by
          simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
            show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hTwe1B]
        have hS3 := wfxTrapCheckState_same EL3 u
        have hIc : ExecInvW W sX (wfxTrapCheckState EL3 u) := execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1
        obtain ⟨e, final, hTrap, hR⟩ := wfxEl3_err hEl3 true hIc (hasEL3_of_execInvW hIc)
          (by simp only [ite_true]; rw [hS3.1]; exact hTwe1)
        simp only [ite_true] at hTrap
        have hC3err : AArch64_CheckForWFxTrap EL3 .WFxType_WFE u = .error e final := by
          simpa [wfxTypePlain, hT3, hTrap] using hC3
        have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFE; pure (tel, false)))
            else pure (tel, false)) u = .error e final := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            Bool.false_eq_true, hC3err]
        refine runOK2_bind_errG hStep ?_
        exact runOK2_weaken_taken (fun _ hd => by unfold TimedWaitTaken; exact Or.inr hd) hR
      · have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFE; pure (tel, false)))
            else pure (tel, false)) u = .ok (EL3, true) u := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            PreSail.readReg_apply, hTwe1B, pure, EStateM.pure]
        refine runOK2_bind_ok hStep ?_
        exact wfeFinish_runOK2P hW hWd hWait ha64 hI hEl3 timeout EL3 true (fun _ => Or.inr (Or.inr ⟨rfl, hTwe1⟩))
    · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
      refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
      exact wfeFinish_runOK2P hW hWd hWait ha64 hI hEl3 timeout tel true
        (fun h => (hTel h).elim Or.inl (fun h2 => Or.inr (Or.inl h2)))

private theorem wfeStepEl2_runOK2P {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX)
    (timeout : Int) (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeStepEl2P timeout tel tr u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeStepEl2P
  cases tr
  · have hEl2Run := el2Query_run u cfg.noAArch32Above cfg.aa64el0
    let q2 := BtiStep.bumpsState (el2Sites u.regs) u
    have hS2 : Drive.Same u q2 := bumpsState_same (el2Sites u.regs) u
    cases hEn : el2At u.regs
    · have hw13 : (do
          if ((← do
               if ((← do
                    if (!false : Bool) then
                      (do if ((← do let w ← readReg Register.PSTATE; pure (w.EL == EL0 : Bool)) : Bool)
                          then pure true
                          else (do let w ← readReg Register.PSTATE; pure (w.EL == EL1 : Bool)))
                    else pure false) : Bool) then EL2Enabled () else pure false) : Bool) then
            (do let w ← IsInHost (); pure (!w : Bool))
          else pure false) u = .ok false q2 := by
        simp only [Bool.not_false, ↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply,
          pstate_get, hEL0, beq_self_eq_true, pure, EStateM.pure, hEl2Run, hEn, Bool.false_eq_true, q2]
      refine runOK2_bind_ok hw13 ?_
      refine runOK2_bind_ok (v := (tel, false)) (t := q2) rfl ?_
      exact wfeStepEl3_runOK2P hW hWd hWait ha64 (execInvW_of_same hI hS2.1 hS2.2.1 hS2.2.2.1)
        hEl3 timeout tel false (fun h => by cases h)
    · have cfg2 : ReadyBtiStep.ExecutionConfig q2.regs := hS2.1.symm ▸ cfg
      have hHostRun := isInHost_run q2 cfg2.el0 cfg2.noAArch32Above cfg2.aa64el0
      let q3 := BtiStep.bumpsState (hostSites q2.regs) q2
      have hS3 : Drive.Same u q3 := by
        have hb := bumpsState_same (hostSites q2.regs) q2
        exact ⟨hb.1.trans hS2.1, hb.2.1.trans hS2.2.1, hb.2.2.1.trans hS2.2.2.1, hb.2.2.2.trans hS2.2.2.2⟩
      have hw13 : (do
          if ((← do
               if ((← do
                    if (!false : Bool) then
                      (do if ((← do let w ← readReg Register.PSTATE; pure (w.EL == EL0 : Bool)) : Bool)
                          then pure true
                          else (do let w ← readReg Register.PSTATE; pure (w.EL == EL1 : Bool)))
                    else pure false) : Bool) then EL2Enabled () else pure false) : Bool) then
            (do let w ← IsInHost (); pure (!w : Bool))
          else pure false) u = .ok (!hostAt q2.regs) q3 := by
        simp only [Bool.not_false, ↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply,
          pstate_get, hEL0, beq_self_eq_true, pure, EStateM.pure, hEl2Run, hEn, hHostRun, q2, q3]
      refine runOK2_bind_ok hw13 ?_
      cases hH : hostAt q2.regs
      · simp only [Bool.not_false]
        cases hTw : featureAt u.regs .FEAT_TWED
        · have hC2 := checkWfxTrapTimed_runP true EL2 q3 (hS3.1.symm ▸ cfg) (.inr (.inl ⟨rfl, hS3.1.symm ▸ hEn⟩))
          cases hT2 : wfxTrapControl true EL2 q3.regs
          · have hC2ok : AArch64_CheckForWFxTrap EL2 .WFxType_WFE q3 = .ok () (wfxTrapCheckState EL2 q3) := by
              simpa [wfxTypePlain, hT2] using hC2
            have hStep : (do
                if true then
                  (do let w14 ← HaveTWEDExt ()
                      if w14 then
                        (do let w15 ← readReg Register.HCR_EL2
                            pure (EL2, (_get_HCR_EL2_Type_TWE w15 == 1#1 : Bool)))
                      else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFE; pure (tel, false)))
                else pure (tel, false)) q3 = .ok (tel, false) (wfxTrapCheckState EL2 q3) := by
              simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hS3.1, hTw,
                Bool.false_eq_true, hC2ok, pure, EStateM.pure]
            refine runOK2_bind_ok hStep ?_
            have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
              have hs := wfxTrapCheckState_same EL2 q3
              exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
            exact wfeStepEl3_runOK2P hW hWd hWait ha64 (execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1)
              hEl3 timeout tel false (fun h => by cases h)
          · have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
              have hs := wfxTrapCheckState_same EL2 q3
              exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
            have hI4 := execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1
            obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTakenP hW ha64 hI4 true (.inr ⟨rfl, hS4.1.symm ▸ hEn⟩)
            have hC2e : AArch64_CheckForWFxTrap EL2 .WFxType_WFE q3 =
                .error (.User (.Error_ExceptionTaken ())) final := by
              simp only [ite_true] at hTrap; simpa [wfxTypePlain, hT2, hTrap] using hC2
            have hErr : (do
                if true then
                  (do let w14 ← HaveTWEDExt ()
                      if w14 then
                        (do let w15 ← readReg Register.HCR_EL2
                            pure (EL2, (_get_HCR_EL2_Type_TWE w15 == 1#1 : Bool)))
                      else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFE; pure (tel, false)))
                else pure (tel, false)) q3 = .error (.User (.Error_ExceptionTaken ())) final := by
              simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hS3.1, hTw,
                Bool.false_eq_true, hC2e]
            exact runOK2_bind_err hErr ((runOK2_user (.Error_ExceptionTaken ()) final).2
              ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)
        · have hStep : (do
              if true then
                (do let w14 ← HaveTWEDExt ()
                    if w14 then
                      (do let w15 ← readReg Register.HCR_EL2
                          pure (EL2, (_get_HCR_EL2_Type_TWE w15 == 1#1 : Bool)))
                    else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFE; pure (tel, false)))
              else pure (tel, false)) q3 =
              .ok (EL2, (_get_HCR_EL2_Type_TWE (Register.HCR_EL2.get u.regs) == 1#1 : Bool)) q3 := by
            simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hS3.1, hTw,
              PreSail.readReg_apply, pure, EStateM.pure]
          refine runOK2_bind_ok hStep ?_
          exact wfeStepEl3_runOK2P hW hWd hWait ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
            hEl3 timeout EL2 (_get_HCR_EL2_Type_TWE (Register.HCR_EL2.get u.regs) == 1#1)
            (fun _ => .inr ⟨rfl, hS3.1.symm ▸ hEn⟩)
      · simp only [Bool.not_true]
        refine runOK2_bind_ok (v := (tel, false)) (t := q3) rfl ?_
        exact wfeStepEl3_runOK2P hW hWd hWait ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
          hEl3 timeout tel false (fun h => by cases h)
  · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
    refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
    exact wfeStepEl3_runOK2P hW hWd hWait ha64 hI hEl3 timeout tel true hTel

private theorem wfeTailTimed_runOK2P {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX)
    (timeout : Int) (seed : BitVec 2) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeTailTimedP timeout seed u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeTailTimedP
  refine runOK2_bind_ok (v := u.regs.PSTATE) (t := u) rfl ?_
  cases hTw : featureAt u.regs .FEAT_TWED
  · have hC1 := checkWfxTrapTimed_runP true EL1 u cfg (.inl rfl)
    have hS1 := wfxTrapCheckState_same EL1 u
    cases hT1 : wfxTrapControl true EL1 u.regs
    · have hC1ok : AArch64_CheckForWFxTrap EL1 .WFxType_WFE u = .ok () (wfxTrapCheckState EL1 u) := by
        simpa [wfxTypePlain, hT1] using hC1
      have hStep : (do
          if ((u.regs.PSTATE.EL == EL0) : Bool) then
            (do let w5 ← HaveTWEDExt ()
                if w5 then
                  (do let sctlr ← SCTLR_read__1 ()
                      pure (EL1, (_get_SCTLRType_nTWE sctlr == 0#1 : Bool)))
                else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFE; pure (seed, false)))
          else pure (seed, false)) u = .ok (seed, false) (wfxTrapCheckState EL1 u) := by
        simp only [hEL0, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run,
          hTw, Bool.false_eq_true, hC1ok, pure, EStateM.pure]
      refine runOK2_bind_ok hStep ?_
      exact wfeStepEl2_runOK2P hW hWd hWait ha64 (execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1)
        hEl3 timeout seed false (fun h => by cases h)
    · have hI1 := execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1
      obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTakenP hW ha64 hI1 true (.inl rfl)
      have hC1e : AArch64_CheckForWFxTrap EL1 .WFxType_WFE u =
          .error (.User (.Error_ExceptionTaken ())) final := by
        simp only [ite_true] at hTrap; simpa [wfxTypePlain, hT1, hTrap] using hC1
      have hErr : (do
          if ((u.regs.PSTATE.EL == EL0) : Bool) then
            (do let w5 ← HaveTWEDExt ()
                if w5 then
                  (do let sctlr ← SCTLR_read__1 ()
                      pure (EL1, (_get_SCTLRType_nTWE sctlr == 0#1 : Bool)))
                else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFE; pure (seed, false)))
          else pure (seed, false)) u = .error (.User (.Error_ExceptionTaken ())) final := by
        simp only [hEL0, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run,
          hTw, Bool.false_eq_true, hC1e]
      exact runOK2_bind_err hErr ((runOK2_user (.Error_ExceptionTaken ()) final).2
        ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)
  · have hSctlr := LdstKit.sctlr1_run u cfg.el0 cfg.noAArch32Above cfg.aa64el0
    let u1 := bumpState 667 (skipState (LdstKit.regime0Sites u.regs) u)
    have hS1 : Drive.Same u u1 := skipState_same (LdstKit.regime0Sites u.regs) u
    have hStep : (do
        if ((u.regs.PSTATE.EL == EL0) : Bool) then
          (do let w5 ← HaveTWEDExt ()
              if w5 then
                (do let sctlr ← SCTLR_read__1 ()
                    pure (EL1, (_get_SCTLRType_nTWE sctlr == 0#1 : Bool)))
              else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFE; pure (seed, false)))
        else pure (seed, false)) u =
        .ok (EL1, (_get_SCTLRType_nTWE (LdstKit.sctlr0 u.regs) == 0#1 : Bool)) u1 := by
      simp only [hEL0, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run,
        hTw, hSctlr, pure, EStateM.pure, u1]
    refine runOK2_bind_ok hStep ?_
    exact wfeStepEl2_runOK2P hW hWd hWait ha64 (execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1)
      hEl3 timeout EL1 (_get_SCTLRType_nTWE (LdstKit.sctlr0 u.regs) == 0#1) (fun _ => .inl rfl)

theorem hintWfe_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX)
      (Hint_WFE timeout .WFxType_WFE u) := by
  let a := bumpState 730 u
  let b := bumpState 731 a
  let c := bumpState 732 b
  let d := bumpState 733 c
  have aDef : bumpState 730 u = a := rfl
  have bDef : bumpState 731 a = b := rfl
  have cDef : bumpState 732 b = c := rfl
  have dDef : bumpState 733 c = d := rfl
  obtain ⟨vA, drawA⟩ : ∃ v, undefined_int_at (nextLabel 730 u) () a = .ok v a := ⟨_, rfl⟩
  obtain ⟨vB, drawB⟩ : ∃ v, undefined_bool_at (nextLabel 731 a) () b = .ok v b := ⟨_, rfl⟩
  obtain ⟨vC, drawC⟩ : ∃ v, undefined_SCTLRType (nextLabel 732 b) () c = .ok v c := ⟨_, rfl⟩
  obtain ⟨vD, drawD⟩ : ∃ v, undefined_bool_at (nextLabel 733 c) () d = .ok v d := ⟨_, rfl⟩
  have hId : ExecInvW W sX d := execInvW_of_same hI rfl rfl rfl
  have hEvLoc : Loc.bBitVec_1 .EventRegister ∈ W := hWait _ (by decide)
  unfold Hint_WFE
  refine runOK2_bind_ok (show (do undefined_int_at (← occLabel 730) ()) u = .ok vA a by
    simp only [Bind.bind, EStateM.bind, occLabel_run, aDef, drawA]) ?_
  refine runOK2_bind_ok (show (do undefined_bool_at (← occLabel 731) ()) a = .ok vB b by
    simp only [Bind.bind, EStateM.bind, occLabel_run, bDef, drawB]) ?_
  refine runOK2_bind_ok (show (do undefined_SCTLRType (← occLabel 732) ()) b = .ok vC c by
    simp only [Bind.bind, EStateM.bind, occLabel_run, cDef, drawC]) ?_
  refine runOK2_bind_ok (show (do undefined_bool_at (← occLabel 733) ()) c = .ok vD d by
    simp only [Bind.bind, EStateM.bind, occLabel_run, dDef, drawD]) ?_
  refine runOK2_bind_ok (show IsEventRegisterSet () d = .ok (Register.EventRegister.get d.regs == 1#1) d from rfl) ?_
  cases hEv : (Register.EventRegister.get d.regs == 1#1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hFt : featureAt d.regs .FEAT_WFxT
    · have hw3 : (do if (← HaveFeatWFxT ()) then LocalTimeoutEvent timeout else pure false) d = .ok false d := by
        simp only [Bind.bind, EStateM.bind, HaveFeatWFxT, feature_run, hFt, Bool.false_eq_true, ↓reduceIte,
          pure, EStateM.pure]
      refine runOK2_bind_ok hw3 ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      let m := bumpState 734 d
      obtain ⟨seed, hSeed⟩ : ∃ v, undefined_bitvector_at (nextLabel 734 d) 2 m = .ok v m := ⟨_, rfl⟩
      refine runOK2_bind_ok (show (do undefined_bitvector_at (← occLabel 734) 2) d = .ok seed m by
        simp only [Bind.bind, EStateM.bind, occLabel_run, hSeed, m]) ?_
      exact wfeTailTimed_runOK2P hW hWd hWait ha64 (execInvW_of_same (v := m) hId rfl rfl rfl) hEl3 timeout seed
    · obtain ⟨elapsed, hTimeout⟩ : ∃ b', LocalTimeoutEvent timeout d = .ok b' (bumpState 8 d) := ⟨_, rfl⟩
      have hw3 : (do if (← HaveFeatWFxT ()) then LocalTimeoutEvent timeout else pure false) d =
          .ok elapsed (bumpState 8 d) := by
        simp only [Bind.bind, EStateM.bind, HaveFeatWFxT, feature_run, hFt, ↓reduceIte, hTimeout]
      refine runOK2_bind_ok hw3 ?_
      cases elapsed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let m := bumpState 734 (bumpState 8 d)
        obtain ⟨seed, hSeed⟩ : ∃ v, undefined_bitvector_at (nextLabel 734 (bumpState 8 d)) 2 m = .ok v m := ⟨_, rfl⟩
        refine runOK2_bind_ok (show (do undefined_bitvector_at (← occLabel 734) 2) (bumpState 8 d) = .ok seed m by
          simp only [Bind.bind, EStateM.bind, occLabel_run, hSeed, m]) ?_
        exact wfeTailTimed_runOK2P hW hWd hWait ha64 (execInvW_of_same (v := m) hId rfl rfl rfl) hEl3 timeout seed
      · simp only [↓reduceIte]
        exact endOfInstruction_runOK2 (execInvW_of_same hId rfl rfl rfl)
  · simp only [↓reduceIte, ClearEventRegister, PreSail.writeReg_apply]
    exact (runOK2_ok () _).2 (execInvW_set_waitLoc hWd (by decide) hEvLoc _ (frames_eventReg 0#1) hId)

private def wfiStepEl3P (timeout : Int) : SailM Unit := do
  let w__18 ← (( do
    if ((← do (HaveEL EL3)) : Bool) then
      (do let w__17 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__17.EL != EL3) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__18 : Bool) then (do (AArch64_CheckForWFxTrap EL3 .WFxType_WFI)) else (pure (()))
  (WaitForInterrupt timeout)

private def wfiTailTimedP (timeout : Int) : SailM Unit := do
  let w__8 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  if ((w__8.EL == EL0) : Bool) then (do (AArch64_CheckForWFxTrap EL1 .WFxType_WFI)) else (pure (()))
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
  if (w__15 : Bool) then (do (AArch64_CheckForWFxTrap EL2 .WFxType_WFI)) else (pure (()))
  wfiStepEl3P timeout

private theorem wfiStepEl3_runOK2P {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfiStepEl3P timeout u) := by
  rcases bit1_cases (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs)) with hNoEl3 | hTwi1
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hNoEl3B : (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) == 1#1) = false := by
      rw [hNoEl3]; rfl
    have hQEL3 : HaveEL EL3 u = .ok true u := by
      rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
    unfold wfiStepEl3P
    have hw18 : (do
        if ((← do HaveEL EL3) : Bool) then
          (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine runOK2_bind_ok hw18 ?_
    simp only [↓reduceIte]
    have hC3 := checkWfxTrapTimed_runP false EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
    have hT3 : wfxTrapControl false EL3 u.regs = false := by
      simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
        show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hNoEl3B]
    have hC3ok : AArch64_CheckForWFxTrap EL3 .WFxType_WFI u = .ok () (wfxTrapCheckState EL3 u) := by
      simpa [wfxTypePlain, hT3] using hC3
    refine runOK2_bind_ok hC3ok ?_
    have hS3 := wfxTrapCheckState_same EL3 u
    obtain ⟨t, ht, hIt⟩ := waitForInterrupt_execInvW hWd hWait (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1) timeout
    rw [ht]; exact (runOK2_ok () t).2 hIt
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hTwi1B : (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) == 1#1) = true := by
      rw [hTwi1]; rfl
    have hQEL3 : HaveEL EL3 u = .ok true u := by
      rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
    unfold wfiStepEl3P
    have hw18 : (do
        if ((← do HaveEL EL3) : Bool) then
          (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine runOK2_bind_ok hw18 ?_
    simp only [↓reduceIte]
    have hC3 := checkWfxTrapTimed_runP false EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
    have hT3 : wfxTrapControl false EL3 u.regs = true := by
      simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
        show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hTwi1B]
    have hS3 := wfxTrapCheckState_same EL3 u
    have hIc : ExecInvW W sX (wfxTrapCheckState EL3 u) := execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1
    obtain ⟨e, final, hTrap, hR⟩ := wfxEl3_err hEl3 false hIc (hasEL3_of_execInvW hIc)
      (by simp only [Bool.false_eq_true, ite_false]; rw [hS3.1]; exact hTwi1)
    simp only [Bool.false_eq_true, ite_false] at hTrap
    have hC3err : AArch64_CheckForWFxTrap EL3 .WFxType_WFI u = .error e final := by
      simpa [wfxTypePlain, hT3, hTrap] using hC3
    refine runOK2_bind_errG hC3err ?_
    exact runOK2_weaken_taken (fun _ hd => by unfold TimedWaitTaken; exact Or.inr hd) hR

private theorem wfiTailTimed_runOK2P {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfiTailTimedP timeout u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfiTailTimedP
  refine runOK2_bind_ok (v := u.regs.PSTATE) (t := u) rfl ?_
  simp only [hEL0, beq_self_eq_true, ↓reduceIte]
  have hC1 := checkWfxTrapTimed_runP false EL1 u cfg (.inl rfl)
  have hS1 := wfxTrapCheckState_same EL1 u
  cases hT1 : wfxTrapControl false EL1 u.regs
  · have hC1ok : AArch64_CheckForWFxTrap EL1 .WFxType_WFI u = .ok () (wfxTrapCheckState EL1 u) := by
      simpa [wfxTypePlain, hT1] using hC1
    refine runOK2_bind_ok hC1ok ?_
    let q1 := wfxTrapCheckState EL1 u
    have hq1r : q1.regs = u.regs := hS1.1
    have hQ1EL0 : (Register.PSTATE.get q1.regs).EL = EL0 := hq1r.symm ▸ hEL0
    have cfg1 : ReadyBtiStep.ExecutionConfig q1.regs := hS1.1.symm ▸ cfg
    have hEl2Run := el2Query_run q1 cfg1.noAArch32Above cfg1.aa64el0
    let q2 := BtiStep.bumpsState (el2Sites q1.regs) q1
    have hS2 : Drive.Same u q2 := by
      have hb := bumpsState_same (el2Sites q1.regs) q1
      exact ⟨hb.1.trans hS1.1, hb.2.1.trans hS1.2.1, hb.2.2.1.trans hS1.2.2.1, hb.2.2.2.trans hS1.2.2.2⟩
    cases hEn : el2At u.regs
    · have hw15 : (do
          if ((← do
               if ((← do
                    if ((← do let w ← readReg Register.PSTATE; pure (w.EL == EL0 : Bool)) : Bool)
                    then pure true
                    else (do let w ← readReg Register.PSTATE; pure (w.EL == EL1 : Bool))) : Bool)
               then EL2Enabled () else pure false) : Bool) then
            (do let w ← IsInHost (); pure (!w : Bool))
          else pure false) q1 = .ok false q2 := by
        simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hq1r, hEL0,
          beq_self_eq_true, ↓reduceIte, pure, EStateM.pure]
        rw [hEl2Run]; simp only [hq1r, hEn, Bool.false_eq_true, ↓reduceIte, EStateM.pure, q2]
      refine runOK2_bind_ok hw15 ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact wfiStepEl3_runOK2P hWd hWait (execInvW_of_same hI hS2.1 hS2.2.1 hS2.2.2.1)
        hEl3 timeout
    · have cfg2 : ReadyBtiStep.ExecutionConfig q2.regs := hS2.1.symm ▸ cfg
      have hHostRun := isInHost_run q2 cfg2.el0 cfg2.noAArch32Above cfg2.aa64el0
      let q3 := BtiStep.bumpsState (hostSites q2.regs) q2
      have hS3 : Drive.Same u q3 := by
        have hb := bumpsState_same (hostSites q2.regs) q2
        exact ⟨hb.1.trans hS2.1, hb.2.1.trans hS2.2.1, hb.2.2.1.trans hS2.2.2.1, hb.2.2.2.trans hS2.2.2.2⟩
      have hw15 : (do
          if ((← do
               if ((← do
                    if ((← do let w ← readReg Register.PSTATE; pure (w.EL == EL0 : Bool)) : Bool)
                    then pure true
                    else (do let w ← readReg Register.PSTATE; pure (w.EL == EL1 : Bool))) : Bool)
               then EL2Enabled () else pure false) : Bool) then
            (do let w ← IsInHost (); pure (!w : Bool))
          else pure false) q1 = .ok (!hostAt q2.regs) q3 := by
        simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hq1r, hEL0,
          beq_self_eq_true, ↓reduceIte, pure, EStateM.pure]
        rw [hEl2Run]; simp only [hq1r, hEn, ↓reduceIte]; rw [← hq1r, EStateM.bind, hHostRun]; rfl
      refine runOK2_bind_ok hw15 ?_
      cases hH : hostAt q2.regs
      · simp only [Bool.not_false, ↓reduceIte]
        have hC2 := checkWfxTrapTimed_runP false EL2 q3 (hS3.1.symm ▸ cfg) (.inr (.inl ⟨rfl, hS3.1.symm ▸ hEn⟩))
        cases hT2 : wfxTrapControl false EL2 q3.regs
        · have hC2ok : AArch64_CheckForWFxTrap EL2 .WFxType_WFI q3 = .ok () (wfxTrapCheckState EL2 q3) := by
            simpa [wfxTypePlain, hT2] using hC2
          refine runOK2_bind_ok hC2ok ?_
          have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
          exact wfiStepEl3_runOK2P hWd hWait (execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1)
            hEl3 timeout
        · have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
          have hI4 := execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1
          obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTakenP hW ha64 hI4 false (.inr ⟨rfl, hS4.1.symm ▸ hEn⟩)
          have hC2e : AArch64_CheckForWFxTrap EL2 .WFxType_WFI q3 =
              .error (.User (.Error_ExceptionTaken ())) final := by
            simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypePlain, hT2, hTrap] using hC2
          exact runOK2_bind_err hC2e ((runOK2_user (.Error_ExceptionTaken ()) final).2
            ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact wfiStepEl3_runOK2P hWd hWait (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
          hEl3 timeout
  · have hI1 := execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1
    obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTakenP hW ha64 hI1 false (.inl rfl)
    have hC1e : AArch64_CheckForWFxTrap EL1 .WFxType_WFI u =
        .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypePlain, hT1, hTrap] using hC1
    exact runOK2_bind_err hC1e ((runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)

theorem hintWfi_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX)
      (Hint_WFI timeout .WFxType_WFI u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hNoTme : featureAt u.regs .FEAT_TME = false := hSync.2.1
  obtain ⟨pending, sample, hIrq, hSampleSame⟩ := interruptPending_same u cfg
  unfold Hint_WFI
  have hw2 : (HaveTME () >>= fun b => if b then (do let w ← readReg Register.TSTATE; pure (w.depth >b 0 : Bool))
      else pure false) u = .ok false u := by
    simp only [Bind.bind, EStateM.bind, HaveTME, feature_run, hNoTme, Bool.false_eq_true, ↓reduceIte,
      pure, EStateM.pure]
  refine runOK2_bind_ok hw2 ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases pending
  · cases hFt : featureAt u.regs .FEAT_WFxT
    · have hw7 : (do
          if ((← do InterruptPending ()) : Bool) then pure true
          else (do if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout else pure false)) u =
          .ok false sample := by
        simp only [Bind.bind, EStateM.bind, hIrq, Bool.false_eq_true, ↓reduceIte, HaveFeatWFxT,
          feature_run, hSampleSame.1, hFt, pure, EStateM.pure]
      refine runOK2_bind_ok hw7 ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact wfiTailTimed_runOK2P hW hWd hWait ha64
        (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
        hEl3 timeout
    · obtain ⟨elapsed, hTimeout⟩ : ∃ b, LocalTimeoutEvent timeout sample = .ok b (bumpState 8 sample) := ⟨_, rfl⟩
      have hw7 : (do
          if ((← do InterruptPending ()) : Bool) then pure true
          else (do if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout else pure false)) u =
          .ok elapsed (bumpState 8 sample) := by
        simp only [Bind.bind, EStateM.bind, hIrq, Bool.false_eq_true, ↓reduceIte, HaveFeatWFxT,
          feature_run, hSampleSame.1, hFt, hTimeout]
      refine runOK2_bind_ok hw7 ?_
      cases elapsed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact wfiTailTimed_runOK2P hW hWd hWait ha64
          (execInvW_of_same (v := bumpState 8 sample) hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
          hEl3 timeout
      · simp only [↓reduceIte]
        exact endOfInstruction_runOK2 (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
  · have hw7 : (do
        if ((← do InterruptPending ()) : Bool) then pure true
        else (do if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout else pure false)) u =
        .ok true sample := by
      simp only [Bind.bind, EStateM.bind, hIrq, ↓reduceIte, pure, EStateM.pure]
    refine runOK2_bind_ok hw7 ?_
    simp only [↓reduceIte]
    exact endOfInstruction_runOK2 (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)

/-- Plain `WFE` hint at the call level, with the call-level taken end `CallTaken`; `hP` is the
unfolded `HintWaitPremise W .SystemHintOp_WFE` (`waitStateLocs ⊆ W`). -/
theorem hintWfeCall_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hP : ∀ l ∈ waitStateLocs, l ∈ W) (hEl3 : WfxEl3Trap W sX) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      ((Call.userSys (.hint .SystemHintOp_WFE)).run u) :=
  runOK2_weaken_taken (fun _ => callTaken_of_timedWaitTaken)
    (hintWfe_runOK2 hW hWd hP ha64 hI hEl3 (Int.shiftl 1 64))

/-- Plain `WFI` hint at the call level (see `hintWfeCall_runOK2`). -/
theorem hintWfiCall_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hP : ∀ l ∈ waitStateLocs, l ∈ W) (hEl3 : WfxEl3Trap W sX) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      ((Call.userSys (.hint .SystemHintOp_WFI)).run u) :=
  runOK2_weaken_taken (fun _ => callTaken_of_timedWaitTaken)
    (hintWfi_runOK2 hW hWd hP ha64 hI hEl3 (Int.shiftl 1 64))

/-- Satisfiability witness for the full hypothesis set of `hintWfe_runOK2`, `hintWfi_runOK2`, `hintWfeCall_runOK2`
and `hintWfiCall_runOK2`: the pilot state with `W = waitStateLocs`. `WfxEl3Trap` holds there because `SCR_EL3` is
outside `W`, so every `ExecInvW` state keeps the pilot's `TWE = TWI = 0`. -/
theorem s3_waitHint_sat :
    ∃ (W : Footprint) (sX u : IsaWitness.Std.State),
      WriteFpOK W ∧ W.Pairwise Exception.Disj ∧ (∀ l ∈ waitStateLocs, l ∈ W) ∧
      sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ WfxEl3Trap W sX ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.hint .SystemHintOp_WFE)).run u) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.hint .SystemHintOp_WFI)).run u) := by
  have hFp : WriteFpOK waitStateLocs := writeFpOK_of_strict fun el hel => by
    rcases hel with rfl | rfl <;>
      exact ⟨pairwise_disj_of_overlap (by decide +kernel), by decide +kernel⟩
  have hDisj : waitStateLocs.Pairwise Exception.Disj :=
    pairwise_disj_of_overlap (by decide +kernel)
  have hNonSec : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  have hEI : ExecInv (witState witMemMapped) (witState witMemMapped) :=
    execInv_start _ ((cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, hNonSec⟩)
      ⟨witRegs_syncCfg, thisInstrA64_iff.2 rfl⟩ witRegs_kernelCfg rfl
  have hI : ExecInvW waitStateLocs (witState witMemMapped) (witState witMemMapped) :=
    execInvW_iff.2 ⟨hEI, Exception.restore_self _ _⟩
  have ha64 : (witState witMemMapped).regs.PSTATE.nRW = 0#1 := rfl
  have hTwe : _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get (witState witMemMapped).regs) = 0#1 := by decide +kernel
  have hTwi : _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get (witState witMemMapped).regs) = 0#1 := by decide +kernel
  have hEl3 : WfxEl3Trap waitStateLocs (witState witMemMapped) := fun event t ht _ h1 => by
    have hr : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get (witState witMemMapped).regs := by
      rw [← (execInvW_iff.1 ht).2]
      first
        | rfl
        | (simp only [Footprint.restore, List.foldl, Loc.copy]; rfl)
    cases event
    · simp only [Bool.false_eq_true, ite_false, hr, hTwi] at h1; exact absurd h1 (by decide)
    · simp only [ite_true, hr, hTwe] at h1; exact absurd h1 (by decide)
  exact ⟨waitStateLocs, witState witMemMapped, witState witMemMapped, hFp, hDisj, fun _ hl => hl,
    ha64, hI, hEl3,
    hintWfeCall_runOK2 hFp hDisj ha64 hI (fun _ hl => hl) hEl3,
    hintWfiCall_runOK2 hFp hDisj ha64 hI (fun _ hl => hl) hEl3⟩


end

end IsaWitness.Std.Cycle.Proof
