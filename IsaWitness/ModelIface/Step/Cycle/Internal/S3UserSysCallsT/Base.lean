/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3TimedWait.Core
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.DebugOff
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a

@[expose] public noncomputable section
/-!
# S3 UserSysCallsT Base Helpers (D1059)

Shared `ExecW`-preserving single-register-write lemmas (`execW_set_loc` and the 10 target
registers) for `UserSysCallsTSubDispatchers` (`read`, `write`, `hint_simple`, `WFE`, `WFI`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3TimedWait

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT

private theorem edeccr_read_run_u (t : State) :
    EDECCR_read () t = .ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t := rfl

theorem execW_set_loc [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} {loc : Loc} (g : Regs → Regs) (hfr : Footprint.Frames [loc] g)
    (hTr : ∀ k ∈ ArchFacts.translationControlLocs, LocAlg.overlap k loc = false)
    (hImp : ImplementationParametersWellFormed u.regs →
      ImplementationParametersWellFormed (g u.regs))
    (hPmu : PmuCountersWellFormed u.regs → PmuCountersWellFormed (g u.regs))
    (hPsEl : (g u.regs).PSTATE.EL = u.regs.PSTATE.EL)
    (hPsNrw : (g u.regs).PSTATE.nRW = u.regs.PSTATE.nRW)
    (hPsAtom : ∀ (f : PField) (v : BitVec f.width),
      Atom.pstate f v ∈ kernelMaintainedCfgAtoms →
      f.get (g u.regs).PSTATE = f.get u.regs.PSTATE)
    (hKeep : (g u.regs).FeatureImpl = u.regs.FeatureImpl ∧
      (g u.regs).ShouldAdvanceIT = u.regs.ShouldAdvanceIT ∧
      (g u.regs).__ThisInstrEnc = u.regs.__ThisInstrEnc ∧
      (g u.regs).__emulator_termination_opcode = u.regs.__emulator_termination_opcode ∧
      (g u.regs).Branchtypetaken = u.regs.Branchtypetaken ∧
      (∀ k, k ≠ .TPIDR_EL0 → (g u.regs).bank_BitVec_64 k = u.regs.bank_BitVec_64 k) ∧
      (∀ k, k ≠ .IsWFEsleep → k ≠ .IsWFIsleep →
        (g u.regs).bank_Bool k = u.regs.bank_Bool k) ∧
      (∀ k, k ≠ ._DormantCtlReg → (g u.regs).bank_BitVec_32 k = u.regs.bank_BitVec_32 k))
    (hI : ExecW sX u) :
    ExecW sX { u with regs := g u.regs } := by
  let v : State := { u with regs := g u.regs }
  have hFeat : v.regs.FeatureImpl = u.regs.FeatureImpl := hKeep.1
  have hB64 : ∀ k, k ≠ .TPIDR_EL0 → v.regs.bank_BitVec_64 k = u.regs.bank_BitVec_64 k :=
    hKeep.2.2.2.2.2.1
  have hBBool : ∀ k, k ≠ .IsWFEsleep → k ≠ .IsWFIsleep →
      v.regs.bank_Bool k = u.regs.bank_Bool k :=
    hKeep.2.2.2.2.2.2.1
  have hB32 : ∀ k, k ≠ ._DormantCtlReg → v.regs.bank_BitVec_32 k = u.regs.bank_BitVec_32 k :=
    hKeep.2.2.2.2.2.2.2
  have hAgreeTr : Agree ArchFacts.translationControlLocs u.regs (g u.regs) := by
    intro k hk
    exact LocAlg.agreeAt_symm (LocAlg.frames_unchanged hfr (fun l' hl' => by
      simp only [List.mem_singleton] at hl'; rw [hl']; exact hTr k hk) u.regs)
  obtain ⟨hCER, ⟨hSync, hA64⟩, hKmc, hIT, hCfgAt, hTInv⟩ := hI
  have hNo32 : noAArch32Above v.regs := by
    unfold noAArch32Above featureAt; rw [hFeat]; exact hCER.1.user.noAArch32Above
  have hUserV : Debug.UserCtx v := by
    refine ⟨?_, ?_, hNo32, ?_, ?_, hPmu hCER.1.user.pmuCounters⟩
    · change v.regs.PSTATE.EL = 0#2; rw [hPsEl]; exact hCER.1.user.el0
    · change v.regs.PSTATE.nRW = 0#1; rw [hPsNrw]; exact hCER.1.user.aarch64
    · unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 featureAt Register.SCR_EL3
        Regs.ref_BitVec_64
      dsimp only; rw [hFeat, hB64 .SCR_EL3 (by decide)]; exact hCER.1.user.securityEncoding
    · unfold featureAt; rw [hFeat]; exact hCER.1.user.aa64el0
  have hNsV : NonSecureCycle v.regs := by
    unfold NonSecureCycle haveEL featureAt Register.SCR_EL3 Regs.ref_BitVec_64
    dsimp only; rw [hFeat, hB64 .SCR_EL3 (by decide)]; exact hCER.2
  have hKmcV : KernelMaintainedCfg v.regs := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      have h0 := hKmc.atoms a ha
      cases a with
      | sys64 reg lo w val =>
        have hne : reg ≠ .TPIDR_EL0 := by
          intro heq; subst heq; simp [kernelMaintainedCfgAtoms] at ha
        unfold Atom.holds at h0 ⊢; simp only [hB64 reg hne]; exact h0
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
        unfold Atom.holds at h0 ⊢
        dsimp only [v]; rw [hPsAtom f val ha]; exact h0
      | _ => simp [kernelMaintainedCfgAtoms] at ha
    · have hed := hB32 ._EDSCR (by decide)
      simpa only [Atom.holds, hed] using hKmc.edscrNonDebug
    · unfold MairEncodingsWellFormed MairByteOk featureAt Register.MAIR_EL1 Register.MAIR_EL2
        Register.MAIR_EL3 Regs.ref_BitVec_64
      simp only [hFeat, hB64 .MAIR_EL1 (by decide), hB64 .MAIR_EL2 (by decide),
        hB64 .MAIR_EL3 (by decide)]
      exact hKmc.mair
    · unfold EL0E0pd1
      simp only [hFeat, hB64 .TCR_EL1 (by decide), hB64 .TCR_EL2 (by decide),
        hB64 .HCR_EL2 (by decide), hB64 .SCR_EL3 (by decide), hB32 .SCR (by decide)]
      exact hKmc.e0pd1
  have hMdscrV : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get v.regs) = 0#1 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get v.regs) = 0#1 := by
    simpa only [Register.MDSCR_EL1, Regs.ref_BitVec_64, hB64 .MDSCR_EL1 (by decide)] using
      hCER.1.off.mdscr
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
      hB32 ._EDSCR (by decide), hB64 .MDCCSR_EL0 (by decide)]
  have hEdeccrV : Debug.Answers (EDECCR_read ()) v 0#32 := by
    obtain ⟨_, hrun, _⟩ := hCER.1.off.noHalt.edeccr u ⟨rfl, rfl, rfl, rfl⟩
    rw [edeccr_read_run_u u] at hrun
    have h0 : Sail.BitVec.updateSubrange (Register._EDECCR.get u.regs) 31 0
        (BitVec.slice (Register.OSECCR_EL1.get u.regs) 0 32) = 0#32 :=
      (EStateM.Result.ok.inj hrun).1
    intro q hq
    refine ⟨q, ?_, rfl, rfl, rfl, rfl⟩
    rw [edeccr_read_run_u q, ← h0]; congr 1
    simp only [hq.1, Register._EDECCR, Register.OSECCR_EL1, Regs.ref_BitVec_32,
      Regs.ref_BitVec_64, hB32 ._EDECCR (by decide), hB64 .OSECCR_EL1 (by decide)]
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
      rw [hKeep.2.2.2.1]; exact hCER.1.cycle.emulatorOff
    · change v.regs.bank_BitVec_32 .EDESR = 0#32
      rw [hB32 .EDESR (by decide)]; exact hCER.1.cycle.edesrZero
  have hBttV : BttNotReset v.regs := by
    change v.regs.Branchtypetaken ≠ BranchType.BranchType_RESET
    rw [hKeep.2.2.2.2.1]; exact hCER.1.btt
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
    rw [hKeep.2.2.1]; exact hA64
  have hITV : Register.ShouldAdvanceIT.get v.regs = false := by
    change v.regs.ShouldAdvanceIT = false
    rw [hKeep.2.1]; exact hIT
  have hCfgAtV : ∀ va, Translate.cfgAt v va = Translate.cfgAt sX va := fun va =>
    (IsaWitness.Std.ArchFacts.cfgAtControlLocal u v va hAgreeTr).trans (hCfgAt va)
  exact ⟨hCERV, ⟨hSyncV, hA64V⟩, hKmcV, hITV, hCfgAtV, hTInv⟩

/-! ## Concrete single-register `ExecW` preservation lemmas -/

theorem execW_of_same [IsaWitness.ModelIface.Step.StepFacts] {sX u v : State}
    (hI : ExecW sX u) (hr : v.regs = u.regs) (hm : v.mem = u.mem) (ht : v.tags = u.tags) :
    ExecW sX v := by
  obtain ⟨hCER, hEF, hKmc, hIT, hCfg, hTI⟩ := hI
  have hTIv : Cycle.TakenInv sX v := by
    obtain ⟨h1, h2, h3, h4⟩ := hTI
    exact ⟨ht.trans h1, fun a ha => h2 a (hm ▸ ha),
      fun va c acc hc d hd => by
        have hmo : Translate.memOf v = Translate.memOf u := by unfold Translate.memOf; rw [hm]
        rw [hmo]; exact h3 va c acc hc d hd,
      fun a ha => by rw [hm]; exact h4 a ha⟩
  have hUserV : Debug.UserCtx v :=
    ⟨by rw [hr]; exact hCER.1.user.el0, by rw [hr]; exact hCER.1.user.aarch64,
     by rw [hr]; exact hCER.1.user.noAArch32Above,
     by rw [hr]; exact hCER.1.user.securityEncoding,
     by rw [hr]; exact hCER.1.user.aa64el0, by rw [hr]; exact hCER.1.user.pmuCounters⟩
  have hNSV : NonSecureCycle v.regs := by rw [hr]; exact hCER.2
  have hKmcV : KernelMaintainedCfg v.regs := by rw [hr]; exact hKmc
  have hSRv : CycleExecReady v :=
    ⟨{ off := ⟨by rw [hr]; exact hCER.1.off.mdscr,
        by
          obtain ⟨w, hedscr, hde, tda, st⟩ := hCER.1.off.noHalt.edscr
          obtain ⟨t0, h0, _⟩ := hedscr u ⟨rfl, rfl, rfl, rfl⟩
          rw [Exception.edscr_read_run u] at h0
          have hw : Exception.edscrB u.regs = w := (EStateM.Result.ok.inj h0).1
          obtain ⟨t1, h1, _⟩ := hCER.1.off.noHalt.edeccr u ⟨rfl, rfl, rfl, rfl⟩
          rw [edeccr_read_run_u u] at h1
          have hze : Sail.BitVec.updateSubrange (Register._EDECCR.get u.regs) 31 0
              (BitVec.slice (Register.OSECCR_EL1.get u.regs) 0 32) = 0#32 :=
            (EStateM.Result.ok.inj h1).1
          exact ⟨⟨w, fun t hs =>
              ⟨t, by rw [Exception.edscr_read_run t, hs.1, hr, hw], rfl, rfl, rfl, rfl⟩,
              hde, tda, st⟩,
            fun t hs => ⟨t, by rw [edeccr_read_run_u t, hs.1, hr, hze], rfl, rfl, rfl, rfl⟩,
            by rw [hr]; exact hCER.1.off.noHalt.edecr⟩,
        speOff_of_regs hUserV hNSV hKmcV,
        by rw [hr]; exact hCER.1.off.speIdle,
        brbeOff_of_regs hUserV hNSV hKmcV⟩,
       user := hUserV,
       cycle := by rw [hr]; exact hCER.1.cycle,
       btt := by rw [hr]; exact hCER.1.btt },
     hNSV⟩
  have hCfgV : ∀ va, Translate.cfgAt v va = Translate.cfgAt sX va := fun va => by
    have hag : Agree ArchFacts.translationControlLocs u.regs v.regs := by
      intro l _; rw [hr]; exact UserView.LocAlg.copy_self l u.regs
    exact (ArchFacts.cfgAtControlLocal u v va hag).trans (hCfg va)
  exact ⟨hSRv, by rw [hr]; exact hEF, by rw [hr]; exact hKmc, by rw [hr]; exact hIT, hCfgV, hTIv⟩

theorem frames_btypeNext (v : BitVec 2) :
    Footprint.Frames [.field .BTypeNext] (Register.BTypeNext.set v) := by
  intro r; cases r; rfl

theorem frames_gpr (i : Fin 31) (v : BitVec 64) :
    Footprint.Frames [.gpr i] (fun r => { r with gpr := r.gpr.set i.val v i.isLt }) := by
  intro r; cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]
  congr 1; apply Vector.ext; intro j hj
  by_cases h : j = i.val
  · subst h; simp
  · simp [Vector.getElem_set_ne, Ne.symm h]

theorem frames_nzcv (n z c v : BitVec 1) :
    Footprint.Frames [.nzcv]
      (fun r => { r with PSTATE := { r.PSTATE with N := n, Z := z, C := c, V := v } }) := by
  intro r; cases r; simp [Footprint.restore, Loc.copy]

theorem frames_tpidr_el0 (v : BitVec 64) :
    Footprint.Frames [.bBitVec_64 .TPIDR_EL0] (Register.TPIDR_EL0.set v) := by
  intro r; cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.TPIDR_EL0, Regs.ref_BitVec_64]
  congr 1; funext k
  by_cases hk : k = .TPIDR_EL0
  · subst hk; simp [RegMap.set]
  · simp [RegMap.set, hk]

theorem frames_fpcr (v : FPCR_Type) :
    Footprint.Frames [.field .FPCR] (Register.FPCR.set v) := by
  intro r; cases r; rfl

theorem frames_fpsr (v : FPSR_Type) :
    Footprint.Frames [.field .FPSR] (Register.FPSR.set v) := by
  intro r; cases r; rfl

private theorem frames_isWFEsleep_u (v : Bool) :
    Footprint.Frames [.bBool .IsWFEsleep] (Register.IsWFEsleep.set v) := by
  intro r; cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.IsWFEsleep, Regs.ref_Bool]
  congr 1; funext k; by_cases hk : k = .IsWFEsleep
  · subst hk; simp [RegMap.set]
  · simp [RegMap.set, hk]

private theorem frames_isWFIsleep_u (v : Bool) :
    Footprint.Frames [.bBool .IsWFIsleep] (Register.IsWFIsleep.set v) := by
  intro r; cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.IsWFIsleep, Regs.ref_Bool]
  congr 1; funext k; by_cases hk : k = .IsWFIsleep
  · subst hk; simp [RegMap.set]
  · simp [RegMap.set, hk]

private theorem frames_dormant_u (f : BitVec 32 → BitVec 32) :
    Footprint.Frames [.bBitVec_32 ._DormantCtlReg]
      (fun r => Register._DormantCtlReg.set (f (Register._DormantCtlReg.get r)) r) := by
  intro r; cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register._DormantCtlReg, Regs.ref_BitVec_32]
  congr 1; funext k; by_cases hk : k = ._DormantCtlReg
  · subst hk; simp [RegMap.set]
  · simp [RegMap.set, hk]

theorem execW_set_eventReg [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (v : BitVec 1) (hI : ExecW sX u) :
    ExecW sX { u with regs := Register.EventRegister.set v u.regs } :=
  execW_set_loc (loc := .bBitVec_1 .EventRegister) (Register.EventRegister.set v)
    (frames_eventReg v) (by decide +kernel) id id rfl rfl (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩ hI

theorem execW_set_btypeNext [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (v : BitVec 2) (hI : ExecW sX u) :
    ExecW sX { u with regs := Register.BTypeNext.set v u.regs } :=
  execW_set_loc (loc := .field .BTypeNext) (Register.BTypeNext.set v)
    (frames_btypeNext v) (by decide +kernel) id id rfl rfl (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩ hI

theorem execW_set_gpr [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (i : Fin 31) (v : BitVec 64) (hI : ExecW sX u) :
    ExecW sX { u with regs := { u.regs with gpr := u.regs.gpr.set i.val v i.isLt } } :=
  execW_set_loc (loc := .gpr i) (fun r => { r with gpr := r.gpr.set i.val v i.isLt })
    (frames_gpr i v) (by intro k hk; revert i; revert k hk; decide +kernel) id id
    rfl rfl (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩ hI

theorem execW_set_nzcv [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (n z c v : BitVec 1) (hI : ExecW sX u) :
    ExecW sX { u with regs :=
      { u.regs with PSTATE := { u.regs.PSTATE with N := n, Z := z, C := c, V := v } } } :=
  execW_set_loc (loc := .nzcv)
    (fun r => { r with PSTATE := { r.PSTATE with N := n, Z := z, C := c, V := v } })
    (frames_nzcv n z c v) (by decide +kernel) id id rfl rfl
    (fun f val ha => by simp [kernelMaintainedCfgAtoms] at ha)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩ hI

theorem execW_set_tpidr_el0 [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (v : BitVec 64) (hI : ExecW sX u) :
    ExecW sX { u with regs := Register.TPIDR_EL0.set v u.regs } :=
  execW_set_loc (loc := .bBitVec_64 .TPIDR_EL0) (Register.TPIDR_EL0.set v)
    (frames_tpidr_el0 v) (by decide +kernel) id id rfl rfl (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl,
      fun k hk => by simp [Register.TPIDR_EL0, Regs.ref_BitVec_64, RegMap.set, hk],
      fun _ _ _ => rfl, fun _ _ => rfl⟩ hI

theorem execW_set_fpcr [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (v : FPCR_Type) (hI : ExecW sX u) :
    ExecW sX { u with regs := Register.FPCR.set v u.regs } :=
  execW_set_loc (loc := .field .FPCR) (Register.FPCR.set v)
    (frames_fpcr v) (by decide +kernel) id id rfl rfl (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩ hI

theorem execW_set_fpsr [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (v : FPSR_Type) (hI : ExecW sX u) :
    ExecW sX { u with regs := Register.FPSR.set v u.regs } :=
  execW_set_loc (loc := .field .FPSR) (Register.FPSR.set v)
    (frames_fpsr v) (by decide +kernel) id id rfl rfl (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩ hI

theorem execW_set_isWFEsleep [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (v : Bool) (hI : ExecW sX u) :
    ExecW sX { u with regs := Register.IsWFEsleep.set v u.regs } :=
  execW_set_loc (loc := .bBool .IsWFEsleep) (Register.IsWFEsleep.set v)
    (frames_isWFEsleep_u v) (by decide +kernel) id id rfl rfl (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun k hk1 _ => by simp [Register.IsWFEsleep, Regs.ref_Bool, RegMap.set, hk1],
      fun _ _ => rfl⟩ hI

theorem execW_set_isWFIsleep [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (v : Bool) (hI : ExecW sX u) :
    ExecW sX { u with regs := Register.IsWFIsleep.set v u.regs } :=
  execW_set_loc (loc := .bBool .IsWFIsleep) (Register.IsWFIsleep.set v)
    (frames_isWFIsleep_u v) (by decide +kernel) id id rfl rfl (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun k _ hk2 => by simp [Register.IsWFIsleep, Regs.ref_Bool, RegMap.set, hk2],
      fun _ _ => rfl⟩ hI

theorem execW_set_dormant [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (f : BitVec 32 → BitVec 32) (hI : ExecW sX u) :
    ExecW sX { u with regs :=
      Register._DormantCtlReg.set (f (Register._DormantCtlReg.get u.regs)) u.regs } :=
  execW_set_loc (loc := .bBitVec_32 ._DormantCtlReg)
    (fun r => Register._DormantCtlReg.set (f (Register._DormantCtlReg.get r)) r)
    (frames_dormant_u f) (by decide +kernel) id id rfl rfl (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun k hk => by simp [Register._DormantCtlReg, Regs.ref_BitVec_32, RegMap.set, hk]⟩ hI

theorem x_set64_execW [IsaWitness.ModelIface.Step.StepFacts]
    {sX u : State} (t : BitVec 5) (v : BitVec 64) (hI : ExecW sX u) :
    ∃ u', X_set t.toNat 64 v u = .ok () u' ∧ ExecW sX u' := by
  rw [IsaWitness.Std.Regs.x_write64_total_spec t.toNat v u t.isLt]
  by_cases ht : t.toNat = 31
  · simp only [ht, ↓reduceIte]
    exact ⟨u, rfl, hI⟩
  · have hlt : t.toNat < 31 := by have := t.isLt; omega
    simp only [ht, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have hset : u.regs.gpr.setIfInBounds t.toNat v = u.regs.gpr.set t.toNat v hlt := by
      apply Vector.ext; intro j hj
      by_cases h : j = t.toNat
      · subst h; simp [Vector.getElem_setIfInBounds, hlt]
      · simp [Vector.getElem_setIfInBounds, Ne.symm h]
    rw [hset]
    exact execW_set_gpr ⟨t.toNat, hlt⟩ v hI

end IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
