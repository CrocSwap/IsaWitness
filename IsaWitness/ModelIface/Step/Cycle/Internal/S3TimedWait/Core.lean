/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3TimedWait
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.DebugOff
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3TimedWait

namespace IsaWitness.ModelIface.Step.S3TimedWait
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-! ## Definitions (ported from v10 `S3TimedWaitCall/Defs.lean` & `WfxWait.lean`) -/

def wfxTypeTimed (event : Bool) : WFxType :=
  if event then .WFxType_WFET else .WFxType_WFIT

def wfxTrapControl (event : Bool) (el : BitVec 2) (r : Regs) : Bool :=
  if el = EL1 then
    (if event then _get_SCTLRType_nTWE (LdstKit.sctlr0 r) else
      _get_SCTLRType_nTWI (LdstKit.sctlr0 r)) == 0#1
  else if el = EL2 then
    (if event then _get_HCR_EL2_Type_TWE (Register.HCR_EL2.get r) else
      _get_HCR_EL2_Type_TWI (Register.HCR_EL2.get r)) == 1#1
  else
    (if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get r) else
      _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get r)) == 1#1

def wfxTrapCheckState (el : BitVec 2) (s : State) : State :=
  let t := bumpState 727 s
  if el = EL1 then bumpState 667 (skipState (LdstKit.regime0Sites s.regs) t) else t

def wfeFinish (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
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
        (do (AArch64_WFxTrap .WFxType_WFET target_el))
      else (pure (())))
  else (do (WaitForEvent timeout))

def wfeStepEl3 (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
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
          (do (AArch64_CheckForWFxTrap EL3 .WFxType_WFET)
              (pure ((target_el, trap)))))
    else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
  wfeFinish timeout target_el trap

def wfeStepEl2 (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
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
          (do (AArch64_CheckForWFxTrap EL2 .WFxType_WFET)
              (pure ((target_el, trap)))))
    else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
  wfeStepEl3 timeout target_el trap

def wfeTailTimed (timeout : Int) (seed : BitVec 2) : SailM Unit := do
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
          (do (AArch64_CheckForWFxTrap EL1 .WFxType_WFET)
              (pure ((target_el, trap)))))
    else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
  wfeStepEl2 timeout target_el trap

def wfiStepEl3 (timeout : Int) : SailM Unit := do
  let w__18 ← (( do
    if ((← do (HaveEL EL3)) : Bool) then
      (do let w__17 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__17.EL != EL3) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__18 : Bool) then (do (AArch64_CheckForWFxTrap EL3 .WFxType_WFIT)) else (pure (()))
  (WaitForInterrupt timeout)

def wfiTailTimed (timeout : Int) : SailM Unit := do
  let w__8 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  if ((w__8.EL == EL0) : Bool) then
    (do (AArch64_CheckForWFxTrap EL1 .WFxType_WFIT))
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
    (do (AArch64_CheckForWFxTrap EL2 .WFxType_WFIT))
  else (pure (()))
  wfiStepEl3 timeout

/-! ## `StepOK` bind helpers & `EndOfInstruction` -/

theorem stepOK_bind_ok {α β : Type} {Is Iw E : State → Prop}
    {m : SailM α} {k : α → SailM β} {s t : State} {a : α}
    (h1 : m s = .ok a t) (h2 : StepOK Is Iw E (k a t)) :
    StepOK Is Iw E ((m >>= k) s) := by
  simp only [Bind.bind, EStateM.bind, h1]; exact h2

theorem stepOK_bind_err {α β : Type} {Is Iw E : State → Prop}
    {m : SailM α} {k : α → SailM β} {s : State}
    (h : StepOK (fun _ => False) Iw E (m s)) :
    StepOK Is Iw E ((m >>= k) s) := by
  cases hm : m s with
  | ok a t => rw [hm] at h; exact False.elim h
  | error e t =>
    simp only [Bind.bind, EStateM.bind, hm]
    rw [hm] at h; cases e <;> exact h

theorem endOfInstruction_stepOK {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hI : ExecInvW W sX u) (hE : ∀ t, ExecInvW W sX t → E t) :
    StepOK (ExecInvW W sX) Iw E (EndOfInstruction () u) := by
  change StepOK (ExecInvW W sX) Iw E (.error (.User (.Error_ExceptionTaken ())) u)
  exact ⟨by decide, by simpa [IsExceptionTaken] using hE u hI⟩

/-! ## State-preservation helpers -/

theorem bumpsState_same (sites : List Nat) (s : State) :
    Drive.Same s (BtiStep.bumpsState sites s) := by
  induction sites generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih =>
    have h := ih (bumpState k s)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem skipState_same (sites : List Nat) (s : State) :
    Drive.Same s (skipState sites s) := by
  induction sites generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih =>
    have h := ih (bumpState k s)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem execInvW_of_same {W : Footprint} {sX u v : State}
    (hI : ExecInvW W sX u) (hregs : v.regs = u.regs) (hmem : v.mem = u.mem)
    (htags : v.tags = u.tags) : ExecInvW W sX v :=
  sI_same u v hregs hmem htags hI

/-! ## Wait-state register write preservation (`ExecInvW`) -/

private theorem waitStateLocs_disj_tr :
    ∀ a ∈ ArchFacts.translationControlLocs, ∀ b ∈ waitStateLocsTW,
      LocAlg.overlap a b = false := by decide +kernel

private theorem waitStateLocs_disj_entry :
    ∀ a ∈ Iesb.entryReadLocs, ∀ b ∈ waitStateLocsTW, LocAlg.overlap a b = false := by
  unfold Iesb.entryReadLocs; decide +kernel

private theorem restore_mem_copy {loc : Loc} :
    ∀ (W : Footprint), W.Pairwise Exception.Disj → loc ∈ W →
      ∀ (a b c : Regs), W.restore a (Loc.copy loc b c) = W.restore a c := by
  intro W hWd hlW
  induction W with
  | nil => cases hlW
  | cons x xs ih =>
    intro a b c
    rw [List.pairwise_cons] at hWd
    rcases List.mem_cons.1 hlW with rfl | hmem
    · simp only [Footprint.restore, List.foldl_cons, LocAlg.copy_dst]
    · simp only [Footprint.restore, List.foldl_cons]
      have hxl : LocAlg.overlap x loc = false := (hWd.1 loc hmem).1
      rw [LocAlg.copy_comm x loc hxl]
      exact ih hWd.2 hmem a b (x.copy a c)

private theorem edeccr_read_run' (t : State) :
    EDECCR_read () t = .ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t := rfl

private theorem execInvW_set_waitLoc {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    {sX u : State} {loc : Loc} (hlWait : loc ∈ waitStateLocsTW) (hlW : loc ∈ W)
    (g : Regs → Regs) (hfr : Footprint.Frames [loc] g)
    (hImp : ImplementationParametersWellFormed u.regs → ImplementationParametersWellFormed (g
      u.regs))
    (hPmu : PmuCountersWellFormed u.regs → PmuCountersWellFormed (g u.regs))
    (hRegsKeep : ∀ (r : Regs),
      (g r).PSTATE = r.PSTATE ∧ (g r).FeatureImpl = r.FeatureImpl ∧
      (g r).ShouldAdvanceIT = r.ShouldAdvanceIT ∧
      (g r).__ThisInstrEnc = r.__ThisInstrEnc ∧
      (g r).__emulator_termination_opcode = r.__emulator_termination_opcode ∧
      (g r).Branchtypetaken = r.Branchtypetaken ∧
      (g r).bank_BitVec_64 = r.bank_BitVec_64 ∧
      (∀ k, k ≠ .IsWFEsleep → k ≠ .IsWFIsleep → (g r).bank_Bool k = r.bank_Bool k) ∧
      (∀ k, k ≠ ._DormantCtlReg → (g r).bank_BitVec_32 k = r.bank_BitVec_32 k))
    (hI : ExecInvW W sX u) :
    ExecInvW W sX { u with regs := g u.regs } := by
  let v : State := { u with regs := g u.regs }
  have hk := hRegsKeep u.regs
  have hPstate : v.regs.PSTATE = u.regs.PSTATE := hk.1
  have hFeat : v.regs.FeatureImpl = u.regs.FeatureImpl := hk.2.1
  have hB64 : v.regs.bank_BitVec_64 = u.regs.bank_BitVec_64 := hk.2.2.2.2.2.2.1
  have hBBool : ∀ k, k ≠ .IsWFEsleep → k ≠ .IsWFIsleep → v.regs.bank_Bool k = u.regs.bank_Bool k :=
    hk.2.2.2.2.2.2.2.1
  have hB32 : ∀ k, k ≠ ._DormantCtlReg → v.regs.bank_BitVec_32 k = u.regs.bank_BitVec_32 k :=
    hk.2.2.2.2.2.2.2.2
  have hAgreeOf : ∀ {ls : List Loc}, (∀ k ∈ ls, LocAlg.overlap k loc = false) →
      Agree ls u.regs (g u.regs) := by
    intro ls hd k hk'
    exact LocAlg.agreeAt_symm (LocAlg.frames_unchanged hfr (fun l' hl' => by
      simp only [List.mem_singleton] at hl'; rw [hl']; exact hd k hk') u.regs)
  obtain ⟨⟨⟨hCER, ⟨hSync, hA64⟩, hKmc, hIT, hCfgAt, hTInv⟩, hAgree⟩, hres⟩ := hI
  have hNo32 : noAArch32Above v.regs := by
    unfold noAArch32Above featureAt; rw [hFeat]; exact hCER.1.user.noAArch32Above
  have hUserV : Debug.UserCtx v := by
    refine ⟨?_, ?_, hNo32, ?_, ?_, hPmu hCER.1.user.pmuCounters⟩
    · change v.regs.PSTATE.EL = 0#2; rw [hPstate]; exact hCER.1.user.el0
    · change v.regs.PSTATE.nRW = 0#1; rw [hPstate]; exact hCER.1.user.aarch64
    · unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 featureAt Register.SCR_EL3
        Regs.ref_BitVec_64
      dsimp only; rw [hFeat, hB64]; exact hCER.1.user.securityEncoding
    · unfold featureAt; rw [hFeat]; exact hCER.1.user.aa64el0
  have hNsV : NonSecureCycle v.regs := by
    unfold NonSecureCycle haveEL featureAt Register.SCR_EL3 Regs.ref_BitVec_64
    dsimp only; rw [hFeat, hB64]; exact hCER.2
  have hKmcV : KernelMaintainedCfg v.regs := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      have h0 := hKmc.atoms a ha
      cases a with
      | sys64 reg lo w val =>
        unfold Atom.holds at h0 ⊢; simp only [hB64]; exact h0
      | sys32 reg lo w val =>
        have hne : reg ≠ ._DormantCtlReg := by
          intro heq; subst heq; simp [kernelMaintainedCfgAtoms] at ha
        unfold Atom.holds at h0 ⊢; simp only [hB32 reg hne]; exact h0
      | sysBool reg b =>
        have hne1 : reg ≠ .IsWFEsleep := by
          intro heq; subst heq; simp [kernelMaintainedCfgAtoms] at ha
        have hne2 : reg ≠ .IsWFIsleep := by
          intro heq; subst heq; simp [kernelMaintainedCfgAtoms] at ha
        unfold Atom.holds at h0 ⊢; simp only [hBBool reg hne1 hne2]; exact h0
      | feature f b =>
        unfold Atom.holds featureAt at h0 ⊢; simp only [hFeat]; exact h0
      | pstate f val =>
        unfold Atom.holds at h0 ⊢; simp only [hPstate]; exact h0
      | _ =>
        simp [kernelMaintainedCfgAtoms] at ha
    · have hed := hB32 ._EDSCR (by decide)
      simpa only [Atom.holds, hed] using hKmc.edscrNonDebug
    · unfold MairEncodingsWellFormed MairByteOk featureAt Register.MAIR_EL1 Register.MAIR_EL2
        Register.MAIR_EL3 Regs.ref_BitVec_64
      simp only [hFeat, hB64]; exact hKmc.mair
    · unfold EL0E0pd1
      simp only [hFeat, hB64, hB32 .SCR (by decide)]; exact hKmc.e0pd1
  have hMdscrV : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get v.regs) = 0#1 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get v.regs) = 0#1 := by
    simpa only [Register.MDSCR_EL1, Regs.ref_BitVec_64, hB64] using hCER.1.off.mdscr
  have hEdscrV : ∃ w, Debug.Answers (EDSCR_read ()) v w ∧
      _get_EDSCR_Type_HDE w = 0#1 ∧ _get_EDSCR_Type_TDA w = 0#1 ∧
      (_get_EDSCR_Type_STATUS w = 1#6 ∨ _get_EDSCR_Type_STATUS w = 2#6) := by
    obtain ⟨w, hw, h1, h2, h3⟩ := hCER.1.off.noHalt.edscr
    obtain ⟨_, hrun, _⟩ := hw u ⟨rfl, rfl, rfl, rfl⟩
    rw [Exception.edscr_read_run u] at hrun
    have hweq : Exception.edscrB u.regs = w := (EStateM.Result.ok.inj hrun).1
    refine ⟨w, fun q hq => ⟨q, ?_, rfl, rfl, rfl, rfl⟩, h1, h2, h3⟩
    rw [Exception.edscr_read_run q, ← hweq]; congr 1
    unfold Exception.edscrB; rw [hq.1]
    simp only [Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32, Regs.ref_BitVec_64,
      hB32 ._EDSCR (by decide), hB64]
  have hEdeccrV : Debug.Answers (EDECCR_read ()) v 0#32 := by
    obtain ⟨_, hrun, _⟩ := hCER.1.off.noHalt.edeccr u ⟨rfl, rfl, rfl, rfl⟩
    rw [edeccr_read_run' u] at hrun
    have h0 : Sail.BitVec.updateSubrange (Register._EDECCR.get u.regs) 31 0
        (BitVec.slice (Register.OSECCR_EL1.get u.regs) 0 32) = 0#32 :=
      (EStateM.Result.ok.inj hrun).1
    intro q hq
    refine ⟨q, ?_, rfl, rfl, rfl, rfl⟩
    rw [edeccr_read_run' q, ← h0]; congr 1
    simp only [hq.1, Register._EDECCR, Register.OSECCR_EL1, Regs.ref_BitVec_32,
      Regs.ref_BitVec_64, hB32 ._EDECCR (by decide), hB64]
  have hEdecrV : _get_EDECR_Type_RCE (Register.EDECR.get v.regs) = 0#1 ∧
      _get_EDECR_Type_OSUCE (Register.EDECR.get v.regs) = 0#1 ∧
      _get_EDECR_Type_SS (Register.EDECR.get v.regs) = 0#1 ∧
      _get_EDECR_Type_PME (Register.EDECR.get v.regs) = 0#1 := by
    simpa only [Register.EDECR, Regs.ref_BitVec_32, hB32 .EDECR (by decide)] using
      hCER.1.off.noHalt.edecr
  have hSpeV : Debug.Answers (StatisticalProfilingEnabled ()) v false :=
    speOff_of_regs hUserV hNsV hKmcV
  have hSpeIdleV : Register.SPESampleInFlight.get v.regs = false := by
    change v.regs.bank_Bool .SPESampleInFlight = false
    rw [hBBool .SPESampleInFlight (by decide) (by decide)]; exact hCER.1.off.speIdle
  have hBrbeV : Debug.Answers (BranchRecordAllowed v.regs.PSTATE.EL) v false :=
    brbeOff_of_regs hUserV hNsV hKmcV
  have hOffV : Debug.Off v := ⟨hMdscrV, ⟨hEdscrV, hEdeccrV, hEdecrV⟩, hSpeV, hSpeIdleV, hBrbeV⟩
  have hCycleV : CycleReady v.regs := by
    refine ⟨?_, ?_⟩
    · change v.regs.__emulator_termination_opcode = none
      rw [hk.2.2.2.2.1]; exact hCER.1.cycle.emulatorOff
    · change v.regs.bank_BitVec_32 .EDESR = 0#32
      rw [hB32 .EDESR (by decide)]; exact hCER.1.cycle.edesrZero
  have hBttV : BttNotReset v.regs := by
    change v.regs.Branchtypetaken ≠ BranchType.BranchType_RESET
    rw [hk.2.2.2.2.2.1]; exact hCER.1.btt
  have hCERV : CycleExecReady v := ⟨⟨hOffV, hUserV, hCycleV, hBttV⟩, hNsV⟩
  have hSyncV : CycleSynchronousEntryConfig v.regs := by
    obtain ⟨⟨hS1, hS2, _, hS4, hS5, hS6, hS7, hS8, hImp0⟩, hTme, hNv2⟩ := hSync
    refine ⟨⟨?_, ?_, hNo32, ?_, ?_, ?_, ?_, ?_, hImp hImp0⟩, ?_, ?_⟩
    · unfold featureAt; rw [hFeat]; exact hS1
    · unfold featureAt; rw [hFeat]; exact hS2
    · unfold featureAt; rw [hFeat]; exact hS4
    · unfold featureAt; rw [hFeat]; exact hS5
    · unfold featureAt; rw [hFeat]; exact hS6
    · unfold featureAt; rw [hFeat]; exact hS7
    · unfold featureAt; rw [hFeat]; exact hS8
    · unfold featureAt; rw [hFeat]; exact hTme
    · unfold featureAt; rw [hFeat]; exact hNv2
  have hA64V : ThisInstrA64 v.regs := by
    change v.regs.__ThisInstrEnc = .__A64
    rw [hk.2.2.2.1]; exact hA64
  have hITV : Register.ShouldAdvanceIT.get v.regs = false := by
    change v.regs.ShouldAdvanceIT = false
    rw [hk.2.2.1]; exact hIT
  have hCfgAtV : ∀ va, Translate.cfgAt v va = Translate.cfgAt sX va := fun va =>
    (IsaWitness.Std.ArchFacts.cfgAtControlLocal u v va
      (hAgreeOf (fun k hk' => waitStateLocs_disj_tr k hk' loc hlWait))).trans (hCfgAt va)
  have hTInvV : Cycle.TakenInv sX v := hTInv
  have hAgreeV : Agree Iesb.entryReadLocs sX.regs v.regs := fun k hk' =>
    LocAlg.agreeAt_trans (hAgree k hk')
      (hAgreeOf (fun k' hk'' => waitStateLocs_disj_entry k' hk'' loc hlWait) k hk')
  have hResV : W.restore sX.regs v.regs = sX.regs := by
    have h1 := restore_mem_copy W hWd hlW sX.regs u.regs (g u.regs)
    have h2 : Loc.copy loc u.regs (g u.regs) = u.regs := by
      simpa [Footprint.restore] using hfr u.regs
    rw [h2] at h1
    exact h1.symm.trans hres
  exact ⟨⟨⟨hCERV, ⟨hSyncV, hA64V⟩, hKmcV, hITV, hCfgAtV, hTInvV⟩, hAgreeV⟩, hResV⟩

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

theorem execInvW_set_eventReg {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W) {sX u : State} (v : BitVec 1) (hI : ExecInvW W sX u) :
    ExecInvW W sX { u with regs := Register.EventRegister.set v u.regs } :=
  execInvW_set_waitLoc (loc := .bBitVec_1 .EventRegister) hWd (by decide) (hWait _ (by decide)) _
    (frames_eventReg v) id id
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩) hI

private theorem execInvW_set_isWFEsleep {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W) {sX u : State} (v : Bool) (hI : ExecInvW W sX u) :
    ExecInvW W sX { u with regs := Register.IsWFEsleep.set v u.regs } :=
  execInvW_set_waitLoc (loc := .bBool .IsWFEsleep) hWd (by decide) (hWait _ (by decide)) _
    (frames_isWFEsleep v) id id
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun k hk1 _ => by simp [Register.IsWFEsleep, Regs.ref_Bool, RegMap.set, hk1],
      fun _ _ => rfl⟩) hI

private theorem execInvW_set_isWFIsleep {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W) {sX u : State} (v : Bool) (hI : ExecInvW W sX u) :
    ExecInvW W sX { u with regs := Register.IsWFIsleep.set v u.regs } :=
  execInvW_set_waitLoc (loc := .bBool .IsWFIsleep) hWd (by decide) (hWait _ (by decide)) _
    (frames_isWFIsleep v) id id
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun k _ hk2 => by simp [Register.IsWFIsleep, Regs.ref_Bool, RegMap.set, hk2],
      fun _ _ => rfl⟩) hI

private theorem execInvW_set_dormant {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W) {sX u : State} (f : BitVec 32 → BitVec 32)
    (hI : ExecInvW W sX u) :
    ExecInvW W sX { u with regs :=
      Register._DormantCtlReg.set (f (Register._DormantCtlReg.get u.regs)) u.regs } :=
  execInvW_set_waitLoc (loc := .bBitVec_32 ._DormantCtlReg) hWd (by decide) (hWait _ (by decide))
    (fun r => Register._DormantCtlReg.set (f (Register._DormantCtlReg.get r)) r)
    (frames_dormant f) id id
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl,
      fun k hk => by simp [Register._DormantCtlReg, Regs.ref_BitVec_32, RegMap.set, hk]⟩) hI

/-! ## Timed WFx trap handoff (`WFxType_WFET` and `WFxType_WFIT`) -/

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

theorem wfxTrapTimed_handoff (event : Bool) (target : BitVec 2) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hNo32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (higher : target ≠ EL0) :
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
  let instr := Register.__ThisInstr.get s.regs
  let r0 := { record with syndrome := Sail.BitVec.updateSubrange record.syndrome 24 20 condition }
  let r1 := { r0 with syndrome :=
    Sail.BitVec.updateSubrange r0.syndrome 1 0 (if event then 0b11#2 else 0b10#2) }
  let r2 := { r1 with syndrome := BitVec.update r1.syndrome 2 (Bit 1#1) }
  let reported := { r2 with syndrome :=
    Sail.BitVec.updateSubrange r2.syndrome 9 5 (Sail.BitVec.extractLsb instr 4 0) }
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
  have hThisInstr : ThisInstr () t = .ok instr t := by
    unfold ThisInstr; simp only [PreSail.readReg_apply, tRegs, instr]
  cases ev : event <;> cases routed : target == EL1 <;>
    cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs <;>
    simp only [AArch64_WFxTrap, wfxTypeTimed, ev, Bind.bind, EStateM.bind, PreSail.readReg_apply,
      assertOK, ArmFull.assert, PreSail.assert, pc, syndrome, conditionOut, hThisInstr,
      routed, query, enabled, tgeDef, BtiStep.bumpsState_regs, tRegs, tge,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte, pure, EStateM.pure,
      reported, r2, r1, r0, el, before, route] <;> rfl

def WfxEl12Trace (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ {u mid tE : State} {el : BitVec 2} {rec : ExceptionRecord},
    ExecInvW W sX u →
    rec.exceptype = .Exception_WFxTrap →
    mid.regs = u.regs → mid.mem = u.mem → mid.tags = u.tags →
    (el = 1#2 ∨ el = 2#2) →
    tE.regs.PSTATE.EL = el →
    (el = EL2 → SimdAccess.el2At u.regs = true) →
    Receipt entrySub el rec u.regs._PC 0 mid tE →
    tE.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR →
    rec.pavalid = false →
    AArch64_TakeException el rec u.regs._PC 0 mid = .error (.User (.Error_ExceptionTaken ())) tE →
    E tE

theorem wfxTrapTimed_el12_done (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} {E : State → Prop}
    (hI : ExecInvW W sX u) (hDone12 : WfxEl12Trace W sX E)
    (event : Bool) {target : BitVec 2}
    (hTarget : target = EL1 ∨ (target = EL2 ∧ el2At u.regs = true)) :
    ∃ final, AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) target u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ E final := by
  have hHigher : target ≠ EL0 := by rcases hTarget with rfl | ⟨rfl, _⟩ <;> decide
  have ⟨⟨⟨hCER, hEF, _, _, _, _⟩, _⟩, _⟩ := hI
  have hNoRme : featureAt u.regs .FEAT_RME = false := hEF.1.1.2.2.2.2.1
  have hNoBrbe : featureAt u.regs .FEAT_BRBE = false := hEF.1.1.2.2.2.2.2.2.1
  obtain ⟨action, before, ⟨rec, el, hAllowed, hKind, _, hNoPa, rfl⟩, same, hEq⟩ :=
    wfxTrapTimed_handoff event target u hCER.1.user.el0 hCER.1.user.aarch64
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
          hNoPa hTaken⟩

theorem wfxTrapTimed_el3_step (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hI : ExecInvW W sX u) (hDone12 : WfxEl12Trace W sX E)
    (hEl3 : WfxEl3Callback W sX Iw E)
    (event : Bool) (h3 : hasEL3 u.regs = true)
    (htw : if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 1#1
           else _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) = 1#1) :
    StepOK (ExecInvW W sX) Iw E
      (AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) EL3 u) := by
  have ⟨⟨⟨hCER, hEF, _, _, _, _⟩, _⟩, _⟩ := hI
  have hNoRme : featureAt u.regs .FEAT_RME = false := hEF.1.1.2.2.2.2.1
  have hNoBrbe : featureAt u.regs .FEAT_BRBE = false := hEF.1.1.2.2.2.2.2.2.1
  obtain ⟨action, before, ⟨rec, el, hAllowed, hKind, _, hNoPa, rfl⟩, same, hEq⟩ :=
    wfxTrapTimed_handoff event EL3 u hCER.1.user.el0 hCER.1.user.aarch64
      hCER.1.user.noAArch32Above hCER.1.user.aa64el0 (by decide)
  change StepOK _ _ _ (AArch64_WFxTrap (wfxTypeTimed event) EL3 u)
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
          hNoPa hTaken⟩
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

theorem wfxTrapTimed_noOk (event : Bool) (target : BitVec 2) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hNo32 : noAArch32Above s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (higher : target ≠ EL0) :
    ∀ a t', AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) target s ≠ .ok a t' :=
  by
  obtain ⟨_, before, ⟨rec, el, _, _, _, _, rfl⟩, _, hEq⟩ :=
    wfxTrapTimed_handoff event target s hel0 ha64 hNo32 haa64 higher
  intro a t' hOk
  change AArch64_WFxTrap (wfxTypeTimed event) target s = .ok a t' at hOk
  rw [hEq] at hOk
  exact IsaWitness.Std.UserView.Decode.takeException_noOk el rec s.regs._PC 0 before a t' hOk

theorem checkWfxTrapTimed_run (event : Bool) (el : BitVec 2) (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (hNo32 : noAArch32Above s.regs)
    (haa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (route : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)) :
    AArch64_CheckForWFxTrap el (wfxTypeTimed event) s =
      let t := wfxTrapCheckState el s
      if wfxTrapControl event el s.regs then AArch64_WFxTrap (wfxTypeTimed event) el t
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
      wfxTypeTimed, wfxTrapCheckState, wfxTrapControl, bank, PreSail.readReg_apply, tRegs] <;>
    split <;> simp_all only [↓reduceIte, EStateM.pure]

theorem wfxTrapCheckState_same (el : BitVec 2) (s : State) :
    Drive.Same s (wfxTrapCheckState el s) := by
  by_cases h1 : el = EL1
  · simp only [wfxTrapCheckState, h1, ↓reduceIte]
    have hs := skipState_same (LdstKit.regime0Sites s.regs) (bumpState 727 s)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  · simp only [wfxTrapCheckState, h1, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Wait actions (`WaitForEvent` / `WaitForInterrupt`), `WFETrapDelay`, `InterruptPending` -/

theorem waitForEvent_execInvW {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W) {sX u : State} (hI : ExecInvW W sX u) (timeout : Int) :
    ∃ t, WaitForEvent timeout u = .ok () t ∧ ExecInvW W sX t := by
  obtain ⟨poll, hPoll⟩ : ∃ b, LocalTimeoutEvent timeout u = .ok b (bumpState 8 u) := ⟨_, rfl⟩
  have hStep : ∀ (v : State), ExecInvW W sX v →
      ExecInvW W sX
        { { v with regs := Register.IsWFEsleep.set true v.regs } with
          regs := Register._DormantCtlReg.set
            (Sail.BitVec.updateSubrange
              (Register._DormantCtlReg.get (Register.IsWFEsleep.set true v.regs)) 10 10 1#1)
            (Register.IsWFEsleep.set true v.regs) } := fun v hv =>
    execInvW_set_dormant hWd hWait (fun x => Sail.BitVec.updateSubrange x 10 10 1#1)
      (execInvW_set_isWFEsleep hWd hWait true hv)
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
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W) {sX u : State} (hI : ExecInvW W sX u) (timeout : Int) :
    ∃ t, WaitForInterrupt timeout u = .ok () t ∧ ExecInvW W sX t := by
  obtain ⟨poll, hPoll⟩ : ∃ b, LocalTimeoutEvent timeout u = .ok b (bumpState 8 u) := ⟨_, rfl⟩
  have hStep : ∀ (v : State), ExecInvW W sX v →
      ExecInvW W sX
        { { v with regs := Register.IsWFIsleep.set true v.regs } with
          regs := Register._DormantCtlReg.set
            (Sail.BitVec.updateSubrange
              (Register._DormantCtlReg.get (Register.IsWFIsleep.set true v.regs)) 0 0 1#1)
            (Register.IsWFIsleep.set true v.regs) } := fun v hv =>
    execInvW_set_dormant hWd hWait (fun x => Sail.BitVec.updateSubrange x 0 0 1#1)
      (execInvW_set_isWFIsleep hWd hWait true hv)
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

theorem wfeTrapDelay_same {target : BitVec 2} (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (hNo32 : noAArch32Above s.regs)
    (haa64 : featureAt s.regs .FEAT_AA64EL0 = true)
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
  · have hHost := isInHost_run b hel0 hNo32 haa64
    have hsHost := bumpsState_same (hostSites b.regs) b
    cases hH : hostAt b.regs <;>
      simp only [WFETrapDelay, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, h1, h2,
        beq_self_eq_true, ↓reduceIte, hHost, hH, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        PreSail.readReg_apply, pure, EStateM.pure]
    · exact ⟨_, _, _, rfl, ⟨hsHost.1.trans bSame.1, hsHost.2.1.trans bSame.2.1,
        hsHost.2.2.1.trans bSame.2.2.1, hsHost.2.2.2.trans bSame.2.2.2⟩⟩
    · exact ⟨_, _, _, rfl, ⟨hsHost.1.trans bSame.1, hsHost.2.1.trans bSame.2.1,
        hsHost.2.2.1.trans bSame.2.2.1, hsHost.2.2.2.trans bSame.2.2.2⟩⟩
  · have hEl2 := el2Query_run b hNo32 haa64
    have hsEl2 := bumpsState_same (el2Sites b.regs) b
    have hEnB : el2At b.regs = true := hEn
    simp only [WFETrapDelay, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, h1, h2,
      show (EL2 == EL1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      hEl2, hEnB, ArmFull.assert, PreSail.assert, PreSail.readReg_apply, pure, EStateM.pure]
    exact ⟨_, _, _, rfl, ⟨hsEl2.1.trans bSame.1, hsEl2.2.1.trans bSame.2.1,
      hsEl2.2.2.1.trans bSame.2.2.1, hsEl2.2.2.2.trans bSame.2.2.2⟩⟩

theorem wfeTrapDelay_same3 (s : State) (hNo32 : noAArch32Above s.regs)
    (h3 : hasEL3 s.regs = true) :
    ∃ de d t, WFETrapDelay EL3 s = .ok (de, d) t ∧ Drive.Same s t := by
  let a := bumpState 728 s
  let b := bumpState 729 a
  obtain ⟨v1, hv1⟩ := undef_pure .bool trivial (nextLabel 728 s) a
  obtain ⟨v2, hv2⟩ := undef_pure .int trivial (nextLabel 729 a) b
  have h1 : undefined_bool_at (nextLabel 728 s) () a = .ok v1 a := hv1
  have h2 : undefined_int_at (nextLabel 729 a) () b = .ok v2 b := hv2
  have aDef : bumpState 728 s = a := rfl
  have bDef : bumpState 729 a = b := rfl
  have hHave3 : haveEL b.regs EL3 = true := by
    change haveEL s.regs EL3 = true; rwa [haveEL3_eq _ hNo32]
  simp only [WFETrapDelay, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, h1, h2,
    show (EL3 == EL1) = false from rfl, show (EL3 == EL2) = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, IsaWitness.Std.Regime.haveEL_run,
    hHave3, ArmFull.assert, PreSail.assert, PreSail.readReg_apply, pure, EStateM.pure]
  exact ⟨_, _, _, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem interruptPending_same (s : State)
    (hel0 : s.regs.PSTATE.EL = 0#2) (hNo32 : noAArch32Above s.regs)
    (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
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
  have el2 : EL2Enabled () b = .ok (el2At s.regs) u := el2Query_run b hNo32 haa64
  have el0 : (Register.PSTATE.get u.regs).EL = EL0 := uRegs.symm ▸ hel0
  have uTune : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1) = !hcrTge s.regs := by
    rw [uRegs]
    rcases BitVec.eq_zero_or_eq_one (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs)) with z | o
    <;> change (_ == 0#1) = !(_ == 1#1)
    · rw [z]; rfl
    · rw [o]; rfl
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
  have sErr (q : State) (same : q.regs = s.regs) :
      IsVirtualSErrorPending () q =
        .ok (_get_HCR_EL2_Type_VSE (Register.HCR_EL2.get s.regs) == 1#1)
          (BtiStep.bumpsState sites q) := by
    have qEL := elUsingSites EL2 q (same.symm ▸ hNo32) el2_ne
    rw [same] at qEL
    have qRun := elUsing_run EL2 q el2_ne
    rw [qEL] at qRun
    unfold IsVirtualSErrorPending
    simp only [Bind.bind, EStateM.bind, qRun, Bool.false_eq_true, ↓reduceIte,
      BtiStep.bumpsState_regs,
      PreSail.readReg_apply, pure, EStateM.pure, same, sites]
  have sameChain (ks : List Nat) (q : State) (hq : Drive.Same s q) :
      Drive.Same s (BtiStep.bumpsState ks q) := by
    have hb := bumpsState_same ks q
    exact ⟨hb.1.trans hq.1, hb.2.1.trans hq.2.1, hb.2.2.1.trans hq.2.2.1, hb.2.2.2.trans hq.2.2.2⟩
  have bumpSame (q : State) (hq : Drive.Same s q) : Drive.Same s (bumpState 8 q) := hq
  have irqDraw (q : State) : ∃ output, VirtualIRQPending () q = .ok output (bumpState 8 q) :=
    ⟨_, rfl⟩
  have fiqDraw (q : State) : ∃ output, VirtualFIQPending () q = .ok output (bumpState 8 q) :=
    ⟨_, rfl⟩
  have regsStable (q : State) : (bumpState 8 q).regs = q.regs := rfl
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
      try simp only [e0, e1, e2, pending, ↓reduceIte, Bool.false_eq_true, EStateM.bind,
        EStateM.pure,
        PreSail.readReg_apply, BtiStep.bumpsState_regs, regsStable, uRegs]
  all_goals refine ⟨_, _, rfl, ?_⟩
  all_goals first
    | with_reducible exact uSame
    | with_reducible exact bumpSame _ uSame
    | with_reducible exact bumpSame _ (bumpSame _ uSame)
    | with_reducible exact sameChain _ _ uSame
    | with_reducible exact sameChain _ _ (bumpSame _ uSame)
    | with_reducible exact sameChain _ _ (bumpSame _ (bumpSame _ uSame))
    | exact uSame
    | exact bumpSame _ uSame
    | exact bumpSame _ (bumpSame _ uSame)
    | exact sameChain _ _ uSame
    | exact sameChain _ _ (bumpSame _ uSame)
    | exact sameChain _ _ (bumpSame _ (bumpSame _ uSame))

end IsaWitness.ModelIface.Step.S3TimedWait
