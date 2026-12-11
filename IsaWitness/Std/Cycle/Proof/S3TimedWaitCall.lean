/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Defs
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Defs
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.HintWaitOutcome
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
public import IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
public import IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxTrapEntry
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxTrapEntry
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxWait
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxWait
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxInterrupt
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxInterrupt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.HintWaitOutcome
public import IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Model.UserView.LocAlg
public import IsaWitness.Std.Kit.LoadStore.Align
import all IsaWitness.Std.Kit.LoadStore.Align
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Base.Draw
import all IsaWitness.Std.Base.Draw

/-!
# S3 TimedWait Call Obligations (`WFET` / `WFIT`: `Hint_WFE` / `Hint_WFI`)

Addresses S3-OPEN-OBLIGATIONS rows 13–14 (`timedWait` in `Wfet` and `Wfit`):
- **Row 14 (normal-end write frame)**: parametric in `waitStateLocs ⊆ W` and `W.Pairwise Disj`,
  where `waitStateLocs = [.bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep,
  .bBitVec_32 ._DormantCtlReg]`. All 4 registers are disjoint from `readyLocs`, `execFrameLocs`,
  `kmcLocs`, `translationControlLocs`, `entryReadLocs`, and `ShouldAdvanceIT`, so every normal-end
  wait/clear write preserves `ExecInvW W sX`.
- **Row 13 (`PartTaken`)**: proves the EL1 and EL2 trap paths (`AArch64_WFxTrap` with
  `.WFxType_WFET` / `.WFxType_WFIT`, for both `FEAT_TWED = false` and `FEAT_TWED = true`) produce
  `ExcTakenDone W sX` (`Exception_WFxTrap`). Keeps the EL3 trap branch explicit via
  `SCR_EL3.TWE = 0#1` / `SCR_EL3.TWI = 0#1` (pending Doug's EL3-trap ruling).
- Also tracks `EndOfInstruction ()` (when timeout or interrupt is already pending): the model
  throws `.Error_ExceptionTaken ()` while staying at EL0 with `ExecInvW W sX` preserved, captured
  as the left disjunct of `TimedWaitTaken W sX`.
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

/-! ## State-preservation helpers -/

theorem bumpsState_same (sites : List Nat) (s : IsaWitness.Std.State) :
    Drive.Same s (BtiStep.bumpsState sites s) := by
  induction sites generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih =>
    have h := ih (bumpState k s)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem skipState_same (sites : List Nat) (s : IsaWitness.Std.State) :
    Drive.Same s (skipState sites s) := by
  induction sites generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih =>
    have h := ih (bumpState k s)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem execInvW_of_same {W : Footprint} {sX u v : IsaWitness.Std.State}
    (hI : ExecInvW W sX u) (hregs : v.regs = u.regs) (hmem : v.mem = u.mem) (htags : v.tags = u.tags) :
    ExecInvW W sX v := by
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 hI
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := execW_iff.1 hEW
  exact execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_iff.2
    ⟨UserView.cycleExecReady_sameRegs hregs h1, hregs ▸ h2, hregs ▸ h3, hregs ▸ h4,
     fun va => (Translate.Proof.cfgAt_regs_only u v va hregs).trans (h5 va),
     IsaWitness.Std.Cycle.takenInv_congr (e := u) hmem htags h6⟩,
    hregs ▸ hAgree⟩, hregs ▸ hres⟩

private theorem waitStateLocs_disj_ready :
    ∀ a ∈ readyLocs, ∀ b ∈ waitStateLocs, LocAlg.overlap a b = false := by decide +kernel

private theorem waitStateLocs_disj_exec :
    ∀ a ∈ execFrameLocs, ∀ b ∈ waitStateLocs, LocAlg.overlap a b = false := by decide +kernel

private theorem waitStateLocs_disj_kmc :
    ∀ a ∈ kmcLocs, ∀ b ∈ waitStateLocs, LocAlg.overlap a b = false := by decide +kernel

private theorem waitStateLocs_disj_tr :
    ∀ a ∈ ArchFacts.translationControlLocs, ∀ b ∈ waitStateLocs, LocAlg.overlap a b = false := by decide +kernel

private theorem waitStateLocs_disj_entry :
    ∀ a ∈ Iesb.entryReadLocs, ∀ b ∈ waitStateLocs, LocAlg.overlap a b = false := by
  unfold Iesb.entryReadLocs; decide +kernel

private theorem waitStateLocs_disj_it :
    ∀ b ∈ waitStateLocs, LocAlg.overlap (.field .ShouldAdvanceIT) b = false := by decide +kernel

theorem execInvW_set_waitLoc {W : Footprint} {sX u : IsaWitness.Std.State}
    (hWd : W.Pairwise Exception.Disj) {loc : Loc} (hlWait : loc ∈ waitStateLocs) (hlW : loc ∈ W)
    (g : Regs → Regs) (hfr : Footprint.Frames [loc] g) (hI : ExecInvW W sX u) :
    ExecInvW W sX { u with regs := g u.regs } := by
  let fp : Footprint := [loc]
  have agreeOf : ∀ {ls : List Loc}, (∀ k ∈ ls, LocAlg.overlap k loc = false) →
      Agree ls u.regs (g u.regs) := by
    intro ls hd k hk
    exact LocAlg.agreeAt_symm (LocAlg.frames_unchanged hfr (fun l' hl' => by
      simp only [List.mem_singleton] at hl'; rw [hl']; exact hd k hk) u.regs)
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 hI
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := execW_iff.1 hEW
  have h1' : CycleExecReady { u with regs := g u.regs } :=
    cycleExecReady_frames_disjoint fp g hfr u
      (fun k hk l' hl' => by
        simp only [fp, List.mem_singleton] at hl'; rw [hl']; exact waitStateLocs_disj_ready k hk loc hlWait) h1
  have h2' : ExecFrame (g u.regs) :=
    execFrame_frames_disjoint fp g hfr
      (fun k hk l' hl' => by
        simp only [fp, List.mem_singleton] at hl'; rw [hl']; exact waitStateLocs_disj_exec k hk loc hlWait) u.regs h2
  have h3' : KernelMaintainedCfg (g u.regs) :=
    kmc_of_agree (agreeOf (fun k hk => waitStateLocs_disj_kmc k hk loc hlWait)) h3
  have h4' : Register.ShouldAdvanceIT.get (g u.regs) = false := by
    have ag := LocAlg.frames_unchanged hfr (fun l' hl' => by
      simp only [List.mem_singleton] at hl'; rw [hl']; exact waitStateLocs_disj_it loc hlWait) u.regs
    have eq := congrArg Register.ShouldAdvanceIT.get ag
    simpa [Loc.copy] using eq.trans h4
  have h5' : ∀ va, Translate.cfgAt { u with regs := g u.regs } va = Translate.cfgAt sX va := fun va =>
    (ArchFacts.cfgAtControlLocal u { u with regs := g u.regs } va
      (agreeOf (fun k hk => waitStateLocs_disj_tr k hk loc hlWait))).trans (h5 va)
  have h6' : TakenInv sX { u with regs := g u.regs } := IsaWitness.Std.Cycle.takenInv_congr (e := u) rfl rfl h6
  have hAg' : Agree Iesb.entryReadLocs sX.regs (g u.regs) := fun k hk =>
    LocAlg.agreeAt_trans (hAgree k hk) (agreeOf (fun k' hk' => waitStateLocs_disj_entry k' hk' loc hlWait) k hk)
  have hRes' : W.restore sX.regs (g u.regs) = sX.regs :=
    Exception.restore_trans hWd _ _ _ hres
      (restore_mono_dup fp W
        (fun l' hl' => by simp only [fp, List.mem_singleton] at hl'; rw [hl']; exact hlW)
        hWd u.regs (g u.regs) (hfr u.regs))
  exact execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_iff.2 ⟨h1', h2', h3', h4', h5', h6'⟩, hAg'⟩, hRes'⟩

theorem frames_eventReg (v : BitVec 1) :
    Footprint.Frames [.bBitVec_1 .EventRegister] (Register.EventRegister.set v) := by
  intro r; cases r
  simp [Footprint.restore, Loc.copy, Register.EventRegister, Regs.ref_BitVec_1]
  ext k; by_cases hk : k = .EventRegister <;> simp [RegMap.set, hk]

private theorem frames_isWFEsleep (v : Bool) :
    Footprint.Frames [.bBool .IsWFEsleep] (Register.IsWFEsleep.set v) := by
  intro r; cases r
  simp [Footprint.restore, Loc.copy, Register.IsWFEsleep, Regs.ref_Bool]
  ext k; by_cases hk : k = .IsWFEsleep <;> simp [RegMap.set, hk]

private theorem frames_isWFIsleep (v : Bool) :
    Footprint.Frames [.bBool .IsWFIsleep] (Register.IsWFIsleep.set v) := by
  intro r; cases r
  simp [Footprint.restore, Loc.copy, Register.IsWFIsleep, Regs.ref_Bool]
  ext k; by_cases hk : k = .IsWFIsleep <;> simp [RegMap.set, hk]

private theorem frames_dormant (f : BitVec 32 → BitVec 32) :
    Footprint.Frames [.bBitVec_32 ._DormantCtlReg]
      (fun r => Register._DormantCtlReg.set (f (Register._DormantCtlReg.get r)) r) := by
  intro r; cases r
  simp [Footprint.restore, Loc.copy, Register._DormantCtlReg, Regs.ref_BitVec_32]
  ext k; by_cases hk : k = ._DormantCtlReg <;> simp [RegMap.set, hk]

/-! ## Timed WFx trap handoff (`WFxType_WFET` and `WFxType_WFIT`) -/

private theorem wfxTrapTimed_handoff (event : Bool) (target : BitVec 2) (s : IsaWitness.Std.State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (higher : target ≠ EL0) :
    Lead (AArch64_WFxTrap (wfxTypeTimed event) target) s (fun action => ∃ record el,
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
  let r1 := { r0 with syndrome := Sail.BitVec.updateSubrange r0.syndrome 1 0 (if event then 0b11#2 else 0b10#2) }
  let r2 := { r1 with syndrome := BitVec.update r1.syndrome 2 (Bit 1#1) }
  let reported := { r2 with syndrome := Sail.BitVec.updateSubrange r2.syndrome 9 5 (Sail.BitVec.extractLsb instr 4 0) }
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
    simp only [AArch64_WFxTrap, wfxTypeTimed, ev, Bind.bind, EStateM.bind, PreSail.readReg_apply,
      assertOK, ArmFull.assert, PreSail.assert, pc, syndrome, conditionOut, hThisInstr,
      routed, query, enabled, tgeDef, BtiStep.bumpsState_regs, tRegs, tge,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte, pure, EStateM.pure,
      reported, r2, r1, r0, el, before, route] <;> rfl

private theorem wfxTrapTimed_excTaken {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (event : Bool) {target : BitVec 2} (hTarget : target = EL1 ∨ (target = EL2 ∧ el2At u.regs = true)) :
    ∃ final, AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) target u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ ExcTakenDone W sX final := by
  have hHigher : target ≠ EL0 := by
    rcases hTarget with rfl | ⟨rfl, _⟩ <;> decide
  obtain ⟨hExec, ⟨hSync, hA64Enc⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  obtain ⟨action, before, ⟨rec, el, hAllowed, hKind, _, hNoPa, rfl⟩, same, hEq⟩ :=
    wfxTrapTimed_handoff event target u cfg hHigher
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

private theorem checkWfxTrapTimed_run (event : Bool) (el : BitVec 2) (s : IsaWitness.Std.State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (route : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)) :
    AArch64_CheckForWFxTrap el (wfxTypeTimed event) s =
      let t := wfxTrapCheckState el s
      if wfxTrapControl event el s.regs then AArch64_WFxTrap (wfxTypeTimed event) el t else .ok () t := by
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
      ↓reduceIte, occLabel_run, tDef, draw, wfxTypeTimed, wfxTrapCheckState,
      wfxTrapControl, bank, PreSail.readReg_apply, tRegs] <;> split <;> simp_all only [↓reduceIte, EStateM.pure]

theorem wfxTrapCheckState_same (el : BitVec 2) (s : IsaWitness.Std.State) :
    Drive.Same s (wfxTrapCheckState el s) := by
  by_cases h1 : el = EL1
  · simp only [wfxTrapCheckState, h1, ↓reduceIte]
    have hs := skipState_same (LdstKit.regime0Sites s.regs) (bumpState 727 s)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  · simp only [wfxTrapCheckState, h1, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Wait actions (`WaitForEvent` / `WaitForInterrupt`) and `WFETrapDelay` -/

theorem waitForEvent_execInvW {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    (timeout : Int) :
    ∃ t, WaitForEvent timeout u = .ok () t ∧ ExecInvW W sX t := by
  obtain ⟨poll, hPoll⟩ : ∃ b, LocalTimeoutEvent timeout u = .ok b (bumpState 8 u) := ⟨_, rfl⟩
  have hSl : Loc.bBool .IsWFEsleep ∈ W := hWait _ (by decide)
  have hDm : Loc.bBitVec_32 ._DormantCtlReg ∈ W := hWait _ (by decide)
  have hStep : ∀ (v : IsaWitness.Std.State), ExecInvW W sX v →
      ExecInvW W sX
        { { v with regs := Register.IsWFEsleep.set true v.regs } with
          regs := Register._DormantCtlReg.set
            (Sail.BitVec.updateSubrange (Register._DormantCtlReg.get (Register.IsWFEsleep.set true v.regs)) 10 10 1#1)
            (Register.IsWFEsleep.set true v.regs) } := fun v hv =>
    execInvW_set_waitLoc hWd (by decide) hDm _ (frames_dormant (fun x => Sail.BitVec.updateSubrange x 10 10 1#1))
      (execInvW_set_waitLoc hWd (by decide) hSl _ (frames_isWFEsleep true) hv)
  cases hEv : (Register.EventRegister.get u.regs == 1#1) <;>
    cases hFt : featureAt u.regs .FEAT_WFxT <;> cases poll <;>
    simp only [WaitForEvent, IsEventRegisterSet, HaveFeatWFxT, feature_run, hEv, hFt, hPoll,
      PreSail.readReg_apply, PreSail.writeReg_apply, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, EnterLowPowerState]
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals first
    | exact hI
    | exact execInvW_of_same hI rfl rfl rfl
    | exact hStep u hI
    | exact hStep (bumpState 8 u) (execInvW_of_same hI rfl rfl rfl)

theorem waitForInterrupt_execInvW {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    (timeout : Int) :
    ∃ t, WaitForInterrupt timeout u = .ok () t ∧ ExecInvW W sX t := by
  obtain ⟨poll, hPoll⟩ : ∃ b, LocalTimeoutEvent timeout u = .ok b (bumpState 8 u) := ⟨_, rfl⟩
  have hSl : Loc.bBool .IsWFIsleep ∈ W := hWait _ (by decide)
  have hDm : Loc.bBitVec_32 ._DormantCtlReg ∈ W := hWait _ (by decide)
  have hStep : ∀ (v : IsaWitness.Std.State), ExecInvW W sX v →
      ExecInvW W sX
        { { v with regs := Register.IsWFIsleep.set true v.regs } with
          regs := Register._DormantCtlReg.set
            (Sail.BitVec.updateSubrange (Register._DormantCtlReg.get (Register.IsWFIsleep.set true v.regs)) 0 0 1#1)
            (Register.IsWFIsleep.set true v.regs) } := fun v hv =>
    execInvW_set_waitLoc hWd (by decide) hDm _ (frames_dormant (fun x => Sail.BitVec.updateSubrange x 0 0 1#1))
      (execInvW_set_waitLoc hWd (by decide) hSl _ (frames_isWFIsleep true) hv)
  cases hFt : featureAt u.regs .FEAT_WFxT <;> cases poll <;>
    simp only [WaitForInterrupt, HaveFeatWFxT, feature_run, hFt, hPoll,
      PreSail.readReg_apply, PreSail.writeReg_apply, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, EnterLowPowerState]
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals first
    | exact hI
    | exact execInvW_of_same hI rfl rfl rfl
    | exact hStep u hI
    | exact hStep (bumpState 8 u) (execInvW_of_same hI rfl rfl rfl)

theorem wfeTrapDelay_same {target : BitVec 2} (s : IsaWitness.Std.State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hTarget : target = EL1 ∨ (target = EL2 ∧ el2At s.regs = true)) :
    ∃ de d t, WFETrapDelay target s = .ok (de, d) t ∧ Drive.Same s t := by
  let a := bumpState 728 s
  let b := bumpState 729 a
  obtain ⟨v1, hv1⟩ := undef_pure .bool trivial (nextLabel 728 s) a
  obtain ⟨v2, hv2⟩ := undef_pure .int trivial (nextLabel 729 a) b
  have h1 : undefined_bool_at (nextLabel 728 s) () a = .ok v1 a := hv1
  have h2 : undefined_int_at (nextLabel 729 a) () b = .ok v2 b := hv2
  have aDef : bumpState 728 s = a := rfl
  have bDef : bumpState 729 a = b := rfl
  have bSame : Drive.Same s b := ⟨rfl, rfl, rfl, rfl⟩
  rcases hTarget with rfl | ⟨rfl, hEn⟩
  · have hHost := isInHost_run b cfg.el0 cfg.noAArch32Above cfg.aa64el0
    have hsHost := bumpsState_same (hostSites b.regs) b
    cases hH : hostAt b.regs <;>
      simp only [WFETrapDelay, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, h1, h2,
        beq_self_eq_true, ↓reduceIte, hHost, hH, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        PreSail.readReg_apply, pure, EStateM.pure]
    · exact ⟨_, _, _, rfl, ⟨hsHost.1.trans bSame.1, hsHost.2.1.trans bSame.2.1,
        hsHost.2.2.1.trans bSame.2.2.1, hsHost.2.2.2.trans bSame.2.2.2⟩⟩
    · exact ⟨_, _, _, rfl, ⟨hsHost.1.trans bSame.1, hsHost.2.1.trans bSame.2.1,
        hsHost.2.2.1.trans bSame.2.2.1, hsHost.2.2.2.trans bSame.2.2.2⟩⟩
  · have hEl2 := el2Query_run b cfg.noAArch32Above cfg.aa64el0
    have hsEl2 := bumpsState_same (el2Sites b.regs) b
    have hEnB : el2At b.regs = true := hEn
    simp only [WFETrapDelay, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, h1, h2,
      show (EL2 == EL1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      hEl2, hEnB, ArmFull.assert, PreSail.assert, PreSail.readReg_apply, pure, EStateM.pure]
    exact ⟨_, _, _, rfl, ⟨hsEl2.1.trans bSame.1, hsEl2.2.1.trans bSame.2.1,
      hsEl2.2.2.1.trans bSame.2.2.1, hsEl2.2.2.2.trans bSame.2.2.2⟩⟩

theorem interruptPending_same (s : IsaWitness.Std.State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ∃ value t, InterruptPending () s = .ok value t ∧ Drive.Same s t := by
  let a := bumpState 735 s
  let b := bumpState 736 a
  obtain ⟨v, hv⟩ := undef_pure .bool trivial (nextLabel 735 s) a
  obtain ⟨w, hw⟩ := undef_pure .bool trivial (nextLabel 736 a) b
  have vRun : undefined_bool_at (nextLabel 735 s) () a = .ok v a := hv
  have wRun : undefined_bool_at (nextLabel 736 a) () b = .ok w b := hw
  have aDef : bumpState 735 s = a := rfl
  have bDef : bumpState 736 a = b := rfl
  let u := BtiStep.bumpsState (el2Sites b.regs) b
  have uSame : Drive.Same s u := bumpsState_same (el2Sites b.regs) b
  have uRegs : u.regs = s.regs := uSame.1
  have el2 : EL2Enabled () b = .ok (el2At s.regs) u := el2Query_run b cfg.noAArch32Above cfg.aa64el0
  have el0 : (Register.PSTATE.get u.regs).EL = EL0 := uRegs.symm ▸ cfg.el0
  have uTune : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1) = !hcrTge s.regs := by
    rw [uRegs]
    rcases BitVec.eq_zero_or_eq_one (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs)) with zero | one
    <;> change (_ == 0#1) = !(_ == 1#1)
    · rw [zero]; rfl
    · rw [one]; rfl
  unfold InterruptPending
  simp only [Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, vRun, wRun, IRQPending,
    __GIC_InterruptPending, FIQPending, IsPhysicalSErrorPending, PreSail.readReg_apply,
    pure, EStateM.pure, el2, el0, beq_self_eq_true, ↓reduceIte, uTune]
  cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs <;>
    simp only [enabled, tge, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte,
      Bool.or_false, Bool.false_or, Bind.bind, EStateM.bind, PreSail.readReg_apply,
      el0, beq_self_eq_true, EStateM.pure, uTune]
  all_goals try exact ⟨_, _, rfl, uSame⟩
  let sites := if hasEL3 s.regs then [490, 487, 488] else [487, 488]
  have sErr (q : IsaWitness.Std.State) (same : q.regs = s.regs) :
      IsVirtualSErrorPending () q =
        .ok (_get_HCR_EL2_Type_VSE (Register.HCR_EL2.get s.regs) == 1#1)
          (BtiStep.bumpsState sites q) := by
    have qEL := elUsingSites EL2 q (same.symm ▸ cfg.noAArch32Above) el2_ne
    rw [same] at qEL
    have qRun := elUsing_run EL2 q el2_ne
    rw [qEL] at qRun
    unfold IsVirtualSErrorPending
    simp only [Bind.bind, EStateM.bind, qRun, Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState_regs,
      PreSail.readReg_apply, pure, EStateM.pure, same, sites]
  have sameChain (ks : List Nat) (q : IsaWitness.Std.State) (hq : Drive.Same s q) :
      Drive.Same s (BtiStep.bumpsState ks q) := by
    have hb := bumpsState_same ks q
    exact ⟨hb.1.trans hq.1, hb.2.1.trans hq.2.1, hb.2.2.1.trans hq.2.2.1, hb.2.2.2.trans hq.2.2.2⟩
  have bumpSame (q : IsaWitness.Std.State) (hq : Drive.Same s q) : Drive.Same s (bumpState 8 q) := hq
  have irqDraw (q : IsaWitness.Std.State) : ∃ output, VirtualIRQPending () q = .ok output (bumpState 8 q) :=
    ⟨_, rfl⟩
  have fiqDraw (q : IsaWitness.Std.State) : ∃ output, VirtualFIQPending () q = .ok output (bumpState 8 q) :=
    ⟨_, rfl⟩
  have regsStable (q : IsaWitness.Std.State) : (bumpState 8 q).regs = q.regs := rfl
  obtain ⟨irq, irqRun⟩ := irqDraw u
  obtain ⟨fiq, fiqRun⟩ := fiqDraw u
  obtain ⟨afterFiq, afterFiqRun⟩ := fiqDraw (bumpState 8 u)
  cases imo : (_get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) == 1#1) <;>
    cases fmo : (_get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) == 1#1) <;>
    cases amo : (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) == 1#1) <;>
    cases irq <;> cases fiq <;> cases afterFiq <;>
    simp only [enabled, uTune, tge, ↓reduceIte, EStateM.bind,
      PreSail.readReg_apply, regsStable, uRegs, imo, fmo, amo, Bool.false_eq_true, EStateM.pure,
      irqRun, fiqRun, afterFiqRun]
  all_goals
    have e0 := sErr u uRegs
    have e1 := sErr (bumpState 8 u) uRegs
    have e2 := sErr (bumpState 8 (bumpState 8 u)) uRegs
    cases pending : (_get_HCR_EL2_Type_VSE (Register.HCR_EL2.get s.regs) == 1#1) <;>
      try simp only [e0, e1, e2, pending, ↓reduceIte, Bool.false_eq_true, EStateM.bind, EStateM.pure,
        PreSail.readReg_apply, BtiStep.bumpsState_regs, regsStable, uRegs]
  all_goals first
    | exact ⟨_, _, rfl, uSame⟩
    | exact ⟨_, _, rfl, bumpSame _ uSame⟩
    | exact ⟨_, _, rfl, bumpSame _ (bumpSame _ uSame)⟩
    | exact ⟨_, _, rfl, sameChain _ _ uSame⟩
    | exact ⟨_, _, rfl, sameChain _ _ (bumpSame _ uSame)⟩
    | exact ⟨_, _, rfl, sameChain _ _ (bumpSame _ (bumpSame _ uSame))⟩

/-! ## Main call obligations: `Hint_WFE` (`WFET`) and `Hint_WFI` (`WFIT`) -/

theorem endOfInstruction_runOK2 {W : Footprint} {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (EndOfInstruction () u) := by
  change RunOK2 _ _ _ (.error (.User (.Error_ExceptionTaken ())) u)
  exact (runOK2_user (.Error_ExceptionTaken ()) u).2
    ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inl hI⟩

theorem runOK2_bind_ok {α β : Type} {Is Iw E : IsaWitness.Std.State → Prop}
    {m : SailM α} {k : α → SailM β} {s t : IsaWitness.Std.State} {v : α}
    (hm : m s = .ok v t) (hk : RunOK2 Is Iw E (k v t)) :
    RunOK2 Is Iw E ((m >>= k) s) := by
  rw [IsaWitness.Std.Regime.bind_okS hm]; exact hk

theorem runOK2_bind_err {α β : Type} {Is Iw E : IsaWitness.Std.State → Prop}
    {m : SailM α} {k : α → SailM β} {s t : IsaWitness.Std.State} {e : exception}
    (hm : m s = .error (.User e) t) (he : RunOK2 Is Iw E (.error (.User e) t : EStateM.Result _ _ β)) :
    RunOK2 Is Iw E ((m >>= k) s) := by
  change RunOK2 Is Iw E (EStateM.bind m k s)
  rw [EStateM.bind, hm]; exact he

private theorem wfeFinish_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) (timeout : Int)
    (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeFinish timeout tel tr u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeFinish
  cases tr
  · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, ht, hIt⟩ := waitForEvent_execInvW hWd hWait hI timeout
    rw [ht]; exact (runOK2_ok () t).2 hIt
  · have hT := hTel rfl
    have hw23 : (if true = true then (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine runOK2_bind_ok hw23 ?_
    simp only [↓reduceIte]
    obtain ⟨de, d, q1, hDel, hSame1⟩ := wfeTrapDelay_same u cfg hT
    refine runOK2_bind_ok hDel ?_
    obtain ⟨w25, hWait25⟩ : ∃ b, WaitForEventUntilDelay de d q1 = .ok b (bumpState 8 q1) := ⟨_, rfl⟩
    refine runOK2_bind_ok hWait25 ?_
    have hIq2 : ExecInvW W sX (bumpState 8 q1) :=
      execInvW_of_same hI hSame1.1 hSame1.2.1 hSame1.2.2.1
    cases w25
    · simp only [Bool.not_false, ↓reduceIte]
      have hTQ2 : tel = EL1 ∨ (tel = EL2 ∧ el2At (bumpState 8 q1).regs = true) :=
        hSame1.1.symm ▸ hT
      obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTaken hW ha64 hIq2 true hTQ2
      simp only [ite_true] at hTrap; rw [hTrap]
      exact (runOK2_user (.Error_ExceptionTaken ()) final).2
        ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
      exact (runOK2_ok () _).2 hIq2

private theorem wfeStepEl3_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hNoEl3 : _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 0#1)
    (timeout : Int) (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeStepEl3 timeout tel tr u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
  have hNoEl3B : (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) == 1#1) = false := by
    rw [hNoEl3]; rfl
  unfold wfeStepEl3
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
    · have hC3 := checkWfxTrapTimed_run true EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
      have hT3 : wfxTrapControl true EL3 u.regs = false := by
        simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
          show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hNoEl3B]
      have hC3ok : AArch64_CheckForWFxTrap EL3 .WFxType_WFET u = .ok () (wfxTrapCheckState EL3 u) := by
        simpa [wfxTypeTimed, hT3] using hC3
      have hStep : (do
          if true then
            (do let w20 ← HaveTWEDExt ()
                if w20 then
                  (do let w21 ← readReg Register.SCR_EL3
                      pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFET; pure (tel, false)))
          else pure (tel, false)) u = .ok (tel, false) (wfxTrapCheckState EL3 u) := by
        simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
          Bool.false_eq_true, hC3ok, pure, EStateM.pure]
      refine runOK2_bind_ok hStep ?_
      have hS3 := wfxTrapCheckState_same EL3 u
      exact wfeFinish_runOK2 hW hWd hWait ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
        timeout tel false (fun h => by cases h)
    · have hStep : (do
          if true then
            (do let w20 ← HaveTWEDExt ()
                if w20 then
                  (do let w21 ← readReg Register.SCR_EL3
                      pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFET; pure (tel, false)))
          else pure (tel, false)) u = .ok (EL3, false) u := by
        simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
          PreSail.readReg_apply, hNoEl3B, pure, EStateM.pure]
      refine runOK2_bind_ok hStep ?_
      exact wfeFinish_runOK2 hW hWd hWait ha64 hI timeout EL3 false (fun h => by cases h)
  · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
    refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
    exact wfeFinish_runOK2 hW hWd hWait ha64 hI timeout tel true hTel

private theorem wfeStepEl2_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hNoEl3 : _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 0#1)
    (timeout : Int) (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeStepEl2 timeout tel tr u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeStepEl2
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
      exact wfeStepEl3_runOK2 hW hWd hWait ha64 (execInvW_of_same hI hS2.1 hS2.2.1 hS2.2.2.1)
        (hS2.1.symm ▸ hNoEl3) timeout tel false (fun h => by cases h)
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
        · have hC2 := checkWfxTrapTimed_run true EL2 q3 (hS3.1.symm ▸ cfg) (.inr (.inl ⟨rfl, hS3.1.symm ▸ hEn⟩))
          cases hT2 : wfxTrapControl true EL2 q3.regs
          · have hC2ok : AArch64_CheckForWFxTrap EL2 .WFxType_WFET q3 = .ok () (wfxTrapCheckState EL2 q3) := by
              simpa [wfxTypeTimed, hT2] using hC2
            have hStep : (do
                if true then
                  (do let w14 ← HaveTWEDExt ()
                      if w14 then
                        (do let w15 ← readReg Register.HCR_EL2
                            pure (EL2, (_get_HCR_EL2_Type_TWE w15 == 1#1 : Bool)))
                      else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFET; pure (tel, false)))
                else pure (tel, false)) q3 = .ok (tel, false) (wfxTrapCheckState EL2 q3) := by
              simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hS3.1, hTw,
                Bool.false_eq_true, hC2ok, pure, EStateM.pure]
            refine runOK2_bind_ok hStep ?_
            have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
              have hs := wfxTrapCheckState_same EL2 q3
              exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
            exact wfeStepEl3_runOK2 hW hWd hWait ha64 (execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1)
              (hS4.1.symm ▸ hNoEl3) timeout tel false (fun h => by cases h)
          · have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
              have hs := wfxTrapCheckState_same EL2 q3
              exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
            have hI4 := execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1
            obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTaken hW ha64 hI4 true (.inr ⟨rfl, hS4.1.symm ▸ hEn⟩)
            have hC2e : AArch64_CheckForWFxTrap EL2 .WFxType_WFET q3 =
                .error (.User (.Error_ExceptionTaken ())) final := by
              simp only [ite_true] at hTrap; simpa [wfxTypeTimed, hT2, hTrap] using hC2
            have hErr : (do
                if true then
                  (do let w14 ← HaveTWEDExt ()
                      if w14 then
                        (do let w15 ← readReg Register.HCR_EL2
                            pure (EL2, (_get_HCR_EL2_Type_TWE w15 == 1#1 : Bool)))
                      else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFET; pure (tel, false)))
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
                    else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFET; pure (tel, false)))
              else pure (tel, false)) q3 =
              .ok (EL2, (_get_HCR_EL2_Type_TWE (Register.HCR_EL2.get u.regs) == 1#1 : Bool)) q3 := by
            simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hS3.1, hTw,
              PreSail.readReg_apply, pure, EStateM.pure]
          refine runOK2_bind_ok hStep ?_
          exact wfeStepEl3_runOK2 hW hWd hWait ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
            (hS3.1.symm ▸ hNoEl3) timeout EL2 (_get_HCR_EL2_Type_TWE (Register.HCR_EL2.get u.regs) == 1#1)
            (fun _ => .inr ⟨rfl, hS3.1.symm ▸ hEn⟩)
      · simp only [Bool.not_true]
        refine runOK2_bind_ok (v := (tel, false)) (t := q3) rfl ?_
        exact wfeStepEl3_runOK2 hW hWd hWait ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
          (hS3.1.symm ▸ hNoEl3) timeout tel false (fun h => by cases h)
  · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
    refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
    exact wfeStepEl3_runOK2 hW hWd hWait ha64 hI hNoEl3 timeout tel true hTel

private theorem wfeTailTimed_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hNoEl3 : _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 0#1)
    (timeout : Int) (seed : BitVec 2) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeTailTimed timeout seed u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeTailTimed
  refine runOK2_bind_ok (v := u.regs.PSTATE) (t := u) rfl ?_
  cases hTw : featureAt u.regs .FEAT_TWED
  · have hC1 := checkWfxTrapTimed_run true EL1 u cfg (.inl rfl)
    have hS1 := wfxTrapCheckState_same EL1 u
    cases hT1 : wfxTrapControl true EL1 u.regs
    · have hC1ok : AArch64_CheckForWFxTrap EL1 .WFxType_WFET u = .ok () (wfxTrapCheckState EL1 u) := by
        simpa [wfxTypeTimed, hT1] using hC1
      have hStep : (do
          if ((u.regs.PSTATE.EL == EL0) : Bool) then
            (do let w5 ← HaveTWEDExt ()
                if w5 then
                  (do let sctlr ← SCTLR_read__1 ()
                      pure (EL1, (_get_SCTLRType_nTWE sctlr == 0#1 : Bool)))
                else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFET; pure (seed, false)))
          else pure (seed, false)) u = .ok (seed, false) (wfxTrapCheckState EL1 u) := by
        simp only [hEL0, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run,
          hTw, Bool.false_eq_true, hC1ok, pure, EStateM.pure]
      refine runOK2_bind_ok hStep ?_
      exact wfeStepEl2_runOK2 hW hWd hWait ha64 (execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1)
        (hS1.1.symm ▸ hNoEl3) timeout seed false (fun h => by cases h)
    · have hI1 := execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1
      obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTaken hW ha64 hI1 true (.inl rfl)
      have hC1e : AArch64_CheckForWFxTrap EL1 .WFxType_WFET u =
          .error (.User (.Error_ExceptionTaken ())) final := by
        simp only [ite_true] at hTrap; simpa [wfxTypeTimed, hT1, hTrap] using hC1
      have hErr : (do
          if ((u.regs.PSTATE.EL == EL0) : Bool) then
            (do let w5 ← HaveTWEDExt ()
                if w5 then
                  (do let sctlr ← SCTLR_read__1 ()
                      pure (EL1, (_get_SCTLRType_nTWE sctlr == 0#1 : Bool)))
                else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFET; pure (seed, false)))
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
              else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFET; pure (seed, false)))
        else pure (seed, false)) u =
        .ok (EL1, (_get_SCTLRType_nTWE (LdstKit.sctlr0 u.regs) == 0#1 : Bool)) u1 := by
      simp only [hEL0, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run,
        hTw, hSctlr, pure, EStateM.pure, u1]
    refine runOK2_bind_ok hStep ?_
    exact wfeStepEl2_runOK2 hW hWd hWait ha64 (execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1)
      (hS1.1.symm ▸ hNoEl3) timeout EL1 (_get_SCTLRType_nTWE (LdstKit.sctlr0 u.regs) == 0#1) (fun _ => .inl rfl)

/-- **Timed WFE (`WFET`) call obligation**: `RunOK2` for `Hint_WFE timeout .WFxType_WFET`.
Handles both `FEAT_TWED = false` and `FEAT_TWED = true`, with the EL3 trap branch kept explicit
via `hNoEl3 : _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 0#1`. -/
theorem hintWfeTimed_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hNoEl3 : _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 0#1) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX)
      (Hint_WFE timeout .WFxType_WFET u) := by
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
      exact wfeTailTimed_runOK2 hW hWd hWait ha64 (execInvW_of_same (v := m) hId rfl rfl rfl) hNoEl3 timeout seed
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
        exact wfeTailTimed_runOK2 hW hWd hWait ha64 (execInvW_of_same (v := m) hId rfl rfl rfl) hNoEl3 timeout seed
      · simp only [↓reduceIte]
        exact endOfInstruction_runOK2 (execInvW_of_same hId rfl rfl rfl)
  · simp only [↓reduceIte, ClearEventRegister, PreSail.writeReg_apply]
    exact (runOK2_ok () _).2 (execInvW_set_waitLoc hWd (by decide) hEvLoc _ (frames_eventReg 0#1) hId)

private theorem wfiStepEl3_runOK2 {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u)
    (hNoEl3 : _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) = 0#1) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfiStepEl3 timeout u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
  have hNoEl3B : (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) == 1#1) = false := by
    rw [hNoEl3]; rfl
  have hQEL3 : HaveEL EL3 u = .ok true u := by
    rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
  unfold wfiStepEl3
  have hw18 : (do
      if ((← do HaveEL EL3) : Bool) then
        (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
      else pure false) u = .ok true u := by
    change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
    simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
      show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
  refine runOK2_bind_ok hw18 ?_
  simp only [↓reduceIte]
  have hC3 := checkWfxTrapTimed_run false EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
  have hT3 : wfxTrapControl false EL3 u.regs = false := by
    simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
      show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hNoEl3B]
  have hC3ok : AArch64_CheckForWFxTrap EL3 .WFxType_WFIT u = .ok () (wfxTrapCheckState EL3 u) := by
    simpa [wfxTypeTimed, hT3] using hC3
  refine runOK2_bind_ok hC3ok ?_
  have hS3 := wfxTrapCheckState_same EL3 u
  obtain ⟨t, ht, hIt⟩ := waitForInterrupt_execInvW hWd hWait (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1) timeout
  rw [ht]; exact (runOK2_ok () t).2 hIt

private theorem wfiTailTimed_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hNoEl3 : _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) = 0#1) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfiTailTimed timeout u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfiTailTimed
  refine runOK2_bind_ok (v := u.regs.PSTATE) (t := u) rfl ?_
  simp only [hEL0, beq_self_eq_true, ↓reduceIte]
  have hC1 := checkWfxTrapTimed_run false EL1 u cfg (.inl rfl)
  have hS1 := wfxTrapCheckState_same EL1 u
  cases hT1 : wfxTrapControl false EL1 u.regs
  · have hC1ok : AArch64_CheckForWFxTrap EL1 .WFxType_WFIT u = .ok () (wfxTrapCheckState EL1 u) := by
      simpa [wfxTypeTimed, hT1] using hC1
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
      exact wfiStepEl3_runOK2 hWd hWait (execInvW_of_same hI hS2.1 hS2.2.1 hS2.2.2.1)
        (hS2.1.symm ▸ hNoEl3) timeout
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
        have hC2 := checkWfxTrapTimed_run false EL2 q3 (hS3.1.symm ▸ cfg) (.inr (.inl ⟨rfl, hS3.1.symm ▸ hEn⟩))
        cases hT2 : wfxTrapControl false EL2 q3.regs
        · have hC2ok : AArch64_CheckForWFxTrap EL2 .WFxType_WFIT q3 = .ok () (wfxTrapCheckState EL2 q3) := by
            simpa [wfxTypeTimed, hT2] using hC2
          refine runOK2_bind_ok hC2ok ?_
          have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
          exact wfiStepEl3_runOK2 hWd hWait (execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1)
            (hS4.1.symm ▸ hNoEl3) timeout
        · have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
          have hI4 := execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1
          obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTaken hW ha64 hI4 false (.inr ⟨rfl, hS4.1.symm ▸ hEn⟩)
          have hC2e : AArch64_CheckForWFxTrap EL2 .WFxType_WFIT q3 =
              .error (.User (.Error_ExceptionTaken ())) final := by
            simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypeTimed, hT2, hTrap] using hC2
          exact runOK2_bind_err hC2e ((runOK2_user (.Error_ExceptionTaken ()) final).2
            ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact wfiStepEl3_runOK2 hWd hWait (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
          (hS3.1.symm ▸ hNoEl3) timeout
  · have hI1 := execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1
    obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTaken hW ha64 hI1 false (.inl rfl)
    have hC1e : AArch64_CheckForWFxTrap EL1 .WFxType_WFIT u =
        .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypeTimed, hT1, hTrap] using hC1
    exact runOK2_bind_err hC1e ((runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)

/-- **Timed WFI (`WFIT`) call obligation**: `RunOK2` for `Hint_WFI timeout .WFxType_WFIT`.
Keeps the EL3 trap branch explicit via `hNoEl3 : _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) = 0#1`. -/
theorem hintWfiTimed_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hNoEl3 : _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) = 0#1) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX)
      (Hint_WFI timeout .WFxType_WFIT u) := by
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
      exact wfiTailTimed_runOK2 hW hWd hWait ha64
        (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
        (hSampleSame.1.symm ▸ hNoEl3) timeout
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
        exact wfiTailTimed_runOK2 hW hWd hWait ha64
          (execInvW_of_same (v := bumpState 8 sample) hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
          (hSampleSame.1.symm ▸ hNoEl3) timeout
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

theorem pairwise_disj_of_overlap {xs : List Loc}
    (h : xs.Pairwise (fun a b => LocAlg.overlap a b = false ∧ LocAlg.overlap b a = false)) :
    xs.Pairwise Exception.Disj :=
  h.imp fun h => h

/-- Non-vacuous satisfiability witness for `hintWfeTimed_runOK2` and `hintWfiTimed_runOK2` on
the pilot state with `W = waitStateLocs`. -/
theorem s3_timedWaitCall_sat :
    ∃ (W : Footprint) (sX u : IsaWitness.Std.State),
      WriteFpOK W ∧ W.Pairwise Exception.Disj ∧ (∀ l ∈ waitStateLocs, l ∈ W) ∧
      sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧
      _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 0#1 ∧
      _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) = 0#1 := by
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
  exact ⟨waitStateLocs, witState witMemMapped, witState witMemMapped, hFp, hDisj, fun _ hl => hl,
    rfl, hI, by decide +kernel, by decide +kernel⟩

/-- Genuine instantiation of both `hintWfeTimed_runOK2` and `hintWfiTimed_runOK2`. -/
example : True := by
  obtain ⟨W, sX, u, hW, hWd, hWait, ha, hI, hTwe, hTwi⟩ := s3_timedWaitCall_sat
  have _ := hintWfeTimed_runOK2 hW hWd hWait ha hI hTwe 0
  have _ := hintWfiTimed_runOK2 hW hWd hWait ha hI hTwi 0
  trivial


end

end IsaWitness.Std.Cycle.Proof
