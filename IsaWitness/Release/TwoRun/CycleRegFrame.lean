/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.SeeFramesDebugOff
public import IsaWitness.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.CycleKeepsUser
public import IsaWitness.Release.TwoRun.CycleBaseline
public import IsaWitness.Release.TwoRun.RetOffLtb
public import IsaWitness.Release.TwoRun.ViewKeep
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `Release.TwoRun.CycleRegFrame`: `Debug.Off` across register-only changes

`debugOff_of_agree`: `Debug.Off` carries from `s` to `t` with the same memory when the registers
agree on `debugOffLocs` (the `S3Narrow.branchReads` of the profiling queries, `MDSCR_EL1`,
`OSECCR_EL1`, `EDECR`, `SPESampleInFlight`, `PSTATE.EL`) and `EDSCR`'s `HDE`, `TDA`, `STATUS`
fields agree (an `EDSCR` write such as `PipeAdv` may change the other bits).
`SeeFramesDebugOff.see_frames_keeps_debugOff_pf` is its `SEE` case. Not a CT0 claim.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Debug IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.Closure.RL
namespace IsaWitness.Release.TwoRun.CycleRegFrame
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]

private def rmte (s : State) := (s.regs, s.mem, s.tags, s.events)

source_projection_frame br_keep : fun (el : BitVec 2) => BranchRecordAllowed el using rmte

source_projection_frame sp_keep : fun (u : Unit) => StatisticalProfilingEnabled u using rmte

private theorem answers_of_branchReads {α : Type} {p : SailM α} {s : State} {r : Regs} {v : α}
    (hq : ActionRequires Cycle.Proof.S3Narrow.branchReads p)
    (hf : Preserves rmte p)
    (hagree : Agree Cycle.Proof.S3Narrow.branchReads s.regs r)
    (hans : Debug.Answers p s v) :
    Debug.Answers p { s with regs := r } v := by
  intro u hsame
  let u0 : State := { u with regs := s.regs }
  have hsame0 : Exception.Drive.Same s u0 := ⟨rfl, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩
  obtain ⟨u0', hrun0, _⟩ := hans u0 hsame0
  have hag : Agree Cycle.Proof.S3Narrow.branchReads u0.regs u.regs := by
    change Agree Cycle.Proof.S3Narrow.branchReads s.regs u.regs
    rw [hsame.1]
    exact hagree
  have hrel := actionRequires_run hq (fun _ hl => hl) u0 u hag rfl
  rw [hrun0] at hrel
  cases hrun : p u with
  | ok v' u' =>
    rw [hrun] at hrel
    have hv : v' = v := hrel.1.symm
    subst hv
    have hrm := hf u
    rw [hrun] at hrm
    change (u'.regs, u'.mem, u'.tags, u'.events) = (u.regs, u.mem, u.tags, u.events) at hrm
    exact ⟨u', hrun, congrArg Prod.fst hrm, congrArg (fun p => p.2.1) hrm,
      congrArg (fun p => p.2.2.1) hrm, congrArg (fun p => p.2.2.2) hrm⟩
  | error e u' =>
    rw [hrun] at hrel
    exact hrel.elim

/-- The registers `Debug.Off` reads, but `EDSCR` (compared by field). -/
@[expose] def debugOffLocs : List Loc :=
  Cycle.Proof.S3Narrow.branchReads ++
    [.bBitVec_64 .MDSCR_EL1, .bBitVec_64 .OSECCR_EL1, .bBitVec_32 .EDECR,
      .bBool .SPESampleInFlight, .pstate .EL]

private theorem get_agree {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (l : Loc)
    (hl : l ∈ ls) : l.copy r r' = r' := h l hl

/-- **`Debug.Off` by register agreement** (same memory). -/
theorem debugOff_of_agree {s t : State} (h : Debug.Off s) (hm : t.mem = s.mem)
    (htags : t.tags = s.tags) (hev : t.events = s.events)
    (hag : Agree debugOffLocs s.regs t.regs)
    (hde : _get_EDSCR_Type_HDE (Exception.edscrB t.regs) =
      _get_EDSCR_Type_HDE (Exception.edscrB s.regs))
    (htda : _get_EDSCR_Type_TDA (Exception.edscrB t.regs) =
      _get_EDSCR_Type_TDA (Exception.edscrB s.regs))
    (hst : _get_EDSCR_Type_STATUS (Exception.edscrB t.regs) =
      _get_EDSCR_Type_STATUS (Exception.edscrB s.regs)) :
    Debug.Off t := by
  have hS : ∀ {α : Type} {p : SailM α} {v : α}, Debug.Answers p { s with regs := t.regs } v →
      Debug.Answers p t v := by
    intro α p v ha u hu
    exact ha u ⟨hu.1, hu.2.1.trans hm, hu.2.2.1.trans htags, hu.2.2.2.trans hev⟩
  have hbr : Agree Cycle.Proof.S3Narrow.branchReads s.regs t.regs :=
    fun l hl => hag l (List.mem_append_left _ hl)
  have m64 : ∀ reg, Loc.bBitVec_64 reg ∈ debugOffLocs →
      t.regs.bank_BitVec_64 reg = s.regs.bank_BitVec_64 reg := fun reg hr =>
    (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 hag hr).symm
  have m32 : ∀ reg, Loc.bBitVec_32 reg ∈ debugOffLocs →
      t.regs.bank_BitVec_32 reg = s.regs.bank_BitVec_32 reg := fun reg hr =>
    (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank32 hag hr).symm
  have hmd : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get s.regs :=
    m64 .MDSCR_EL1 (by simp [debugOffLocs])
  have hos : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs :=
    m64 .OSECCR_EL1 (by simp [debugOffLocs])
  have hed : Register.EDECR.get t.regs = Register.EDECR.get s.regs :=
    m32 .EDECR (by simp [debugOffLocs])
  have hsp : Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs := by
    have hc := congrArg (fun q : Regs => q.bank_Bool .SPESampleInFlight)
      (get_agree hag (.bBool .SPESampleInFlight) (by simp [debugOffLocs]))
    simpa [Loc.copy] using hc.symm
  have hEL : t.regs.PSTATE.EL = s.regs.PSTATE.EL := by
    have hc := congrArg (fun q : Regs => PField.EL.get q.PSTATE)
      (get_agree hag (.pstate .EL) (by simp [debugOffLocs]))
    exact hc.symm
  obtain ⟨w, hedscr, hde0, tda0, st0⟩ := h.noHalt.edscr
  obtain ⟨u, before, _⟩ := hedscr s ⟨rfl, rfl, rfl, rfl⟩
  have hr : EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl
  rw [hr] at before
  have hw : Exception.edscrB s.regs = w := (EStateM.Result.ok.inj before).1
  subst hw
  obtain ⟨u1, raw, _⟩ := hCfg.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u2, zero, _⟩ := h.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have hraw : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 :=
    (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have hedeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have h0 := hCfg.edeccr_answers t
    rwa [hos, hraw] at h0
  have hspeT : Debug.Answers (StatisticalProfilingEnabled ()) t false := by
    apply hS
    exact answers_of_branchReads (Cycle.Proof.S3Narrow.statisticalProfilingQuery ()) (sp_keep ())
      hbr h.speOff
  have hbrbeT : Debug.Answers (BranchRecordAllowed t.regs.PSTATE.EL) t false := by
    rw [hEL]
    apply hS
    exact answers_of_branchReads (Cycle.Proof.S3Narrow.branchRecordAllowedQuery _) (br_keep _)
      hbr h.brbeOff
  exact ⟨hmd ▸ h.mdscr,
    ⟨⟨Exception.edscrB t.regs, hCfg.edscr_answers t,
      hde ▸ hde0, htda ▸ tda0, hst ▸ st0⟩,
      hedeccrT, hed ▸ h.noHalt.edecr⟩,
    hspeT, hsp ▸ h.speIdle, hbrbeT⟩


/-! ## The cycle's bookkeeping register writes -/

open IsaWitness.ModelIface.Step.TwoRun (fetchAddrFp fetchAddrSet fetchAddr_frames midRestFp
  midRest midRest_frames condFp condSet cond_frames midState pipe_frames fetchInstrRegs)
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)

/-- The fetch's register writes. -/
@[expose] def fetchInstrFp : List Loc :=
  [.bBool .InGuardedPage, .bBool .__InstructionStep, .field .BTypeCompatible]

/-- Every register the cycle's bookkeeping writes before the decode touch: the prefix's
`EDSCR.PipeAdv`, the fetch address's `ShouldAdvance*`, the fetch's `BTypeCompatible`,
`__InstructionStep`, `InGuardedPage`, and `userMid`'s `__ThisInstr*`, `__BranchTaken`,
`__ExclusiveMonitorSet`, `__currentCond`. -/
@[expose] def bookFp : List Loc :=
  [.bBitVec_32 ._EDSCR] ++ fetchAddrFp ++ fetchInstrFp ++ midRestFp ++ condFp

/-- `t` is `s` after bookkeeping register writes: the registers outside `bookFp` are `s`'s,
`EDSCR`'s `HDE`, `TDA`, `STATUS` fields are kept, and memory, tags and events are unchanged. -/
structure BookKeep (s t : State) : Prop where
  out : ∀ l, (∀ w ∈ bookFp, w.overlaps l = false) → l.copy s.regs t.regs = t.regs
  hde : _get_EDSCR_Type_HDE (Exception.edscrB t.regs) =
    _get_EDSCR_Type_HDE (Exception.edscrB s.regs)
  tda : _get_EDSCR_Type_TDA (Exception.edscrB t.regs) =
    _get_EDSCR_Type_TDA (Exception.edscrB s.regs)
  status : _get_EDSCR_Type_STATUS (Exception.edscrB t.regs) =
    _get_EDSCR_Type_STATUS (Exception.edscrB s.regs)
  mem : t.mem = s.mem
  tags : t.tags = s.tags
  events : t.events = s.events

theorem BookKeep.agree {s t : State} (h : BookKeep s t) {ls : List Loc}
    (hd : ∀ l ∈ ls, ∀ w ∈ bookFp, w.overlaps l = false) : Agree ls s.regs t.regs :=
  fun l hl => h.out l (hd l hl)

theorem BookKeep.debugOff {s t : State} (h : BookKeep s t) (hoff : Debug.Off s) : Debug.Off t :=
  debugOff_of_agree hoff h.mem h.tags h.events (h.agree (by decide)) h.hde h.tda h.status


section facts
variable {s t : State} (h : BookKeep s t)
include h

private theorem cp {l : Loc} (hl : ∀ w ∈ bookFp, w.overlaps l = false) :
    l.copy s.regs t.regs = t.regs := h.out l hl

theorem BookKeep.featureImpl : t.regs.FeatureImpl = s.regs.FeatureImpl := by
  have e := congrArg (fun q : Regs => q.FeatureImpl) (cp h (l := .field .FeatureImpl) (by decide))
  simpa [Loc.copy] using e.symm

theorem BookKeep.featureAt (f : Feature) : featureAt t.regs f = featureAt s.regs f :=
  IsaWitness.Std.featureAt_congr h.featureImpl f

theorem BookKeep.pc : t.regs._PC = s.regs._PC := by
  have e := congrArg (fun q : Regs => q._PC) (cp h (l := .field ._PC) (by decide))
  simpa [Loc.copy] using e.symm

theorem BookKeep.see : Register.SEE.get t.regs = Register.SEE.get s.regs := by
  have e := congrArg (fun q : Regs => q.bank_Int .SEE) (cp h (l := .bInt .SEE) (by decide))
  simpa [Loc.copy] using e.symm

theorem BookKeep.gpr (i : Fin 31) : t.regs.gpr[i] = s.regs.gpr[i] := by
  have e := congrArg (fun q : Regs => q.gpr[i]) (cp h (l := .gpr i) (by revert i; decide))
  simpa [Loc.copy] using e.symm

theorem BookKeep.pstate (f : PField) (hf : ∀ w ∈ bookFp, w.overlaps (.pstate f) = false) :
    f.get t.regs.PSTATE = f.get s.regs.PSTATE := by
  have hread := congrArg (fun q : Regs => f.get q.PSTATE) (cp h hf)
  cases f <;> exact hread.symm

theorem BookKeep.bttNotReset : UserView.BttNotReset t.regs ↔ UserView.BttNotReset s.regs := by
  have e := congrArg (fun q : Regs => q.Branchtypetaken)
    (cp h (l := .field .Branchtypetaken) (by decide))
  simp only [Loc.copy] at e
  simp only [UserView.BttNotReset, ← e]

theorem BookKeep.edesrZero : EdesrZero t.regs ↔ EdesrZero s.regs := by
  have e := IsaWitness.Release.Export.TwoRunRegAgree.agree_bank32
    (h.agree (ls := [.bBitVec_32 .EDESR]) (by decide)) (reg := .EDESR) (by simp)
  simp only [EdesrZero, Register.EDESR, Regs.ref_BitVec_32]
  rw [e]

theorem BookKeep.emulatorOff : EmulatorTerminationOff t.regs ↔ EmulatorTerminationOff s.regs := by
  have e := congrArg (fun q : Regs => q.__emulator_termination_opcode)
    (cp h (l := .field .__emulator_termination_opcode) (by decide))
  simp only [Loc.copy] at e
  simp only [EmulatorTerminationOff, ← e]

theorem BookKeep.cfgAt (va : BitVec 64) : Translate.cfgAt t va = Translate.cfgAt s va :=
  IsaWitness.Export.C2.cfgAtControlLocal s t va (h.agree (by decide))

theorem BookKeep.viewKeep : ViewKeep.ViewKeep s t :=
  ViewKeep.viewKeep_of_cfg_mem h.cfgAt h.mem

theorem BookKeep.brbeOffR : IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR s.regs →
    IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR t.regs := by
  intro ⟨a, b, c, d⟩
  have hEL : t.regs.PSTATE.EL = s.regs.PSTATE.EL := h.pstate .EL (by decide)
  have hM := IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64
    (h.agree (ls := [.bBitVec_64 .MDCR_EL3]) (by decide)) (reg := .MDCR_EL3) (by simp)
  refine ⟨hEL ▸ a, (h.featureAt _).trans b, ?_, ?_⟩
  · simp only [Regime.haveEL, h.featureAt] at c ⊢; exact c
  · simp only [Register.MDCR_EL3, Regs.ref_BitVec_64] at d ⊢; rw [← hM]; exact d

theorem BookKeep.census : CensusReady s.regs → CensusReady t.regs := fun hc =>
  IsaWitness.Release.Export.CycleKeepsUser.census_of_agree (h.agree (by decide)) hc

private theorem bank64 {reg : Bank_BitVec_64}
    (hd : ∀ w ∈ bookFp, w.overlaps (.bBitVec_64 reg) = false) :
    t.regs.bank_BitVec_64 reg = s.regs.bank_BitVec_64 reg :=
  (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64
    (h.agree (ls := [.bBitVec_64 reg]) (by simpa using hd)) (by simp)).symm

private theorem bankInt {reg : Bank_Int} (hd : ∀ w ∈ bookFp, w.overlaps (.bInt reg) = false) :
    t.regs.bank_Int reg = s.regs.bank_Int reg := by
  have e := congrArg (fun q : Regs => q.bank_Int reg) (cp h hd)
  simpa [Loc.copy] using e.symm

theorem BookKeep.userCtx (hu : Debug.UserCtx s) : Debug.UserCtx t := by
  have hEL : t.regs.PSTATE.EL = s.regs.PSTATE.EL := h.pstate .EL (by decide)
  have hRW : t.regs.PSTATE.nRW = s.regs.PSTATE.nRW := h.pstate .nRW (by decide)
  have hSCR : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs := bank64 h (by decide)
  have hN : Register.NUM_PMU_COUNTERS.get t.regs = Register.NUM_PMU_COUNTERS.get s.regs :=
    bankInt h (by decide)
  obtain ⟨a, b, c, d, e, f⟩ := hu
  refine ⟨hEL ▸ a, hRW ▸ b, ?_, ?_, (h.featureAt _).trans e, ?_⟩
  · simp only [h.featureAt]; exact c
  · simp only [SecurityEncodingValid, effectiveSCR_EL3_NS, rmeEL3, h.featureAt, hSCR]; exact d
  · simp only [PmuCountersWellFormed, hN]; exact f

theorem BookKeep.quietPend :
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend t.regs ↔
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs := by
  have hH : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs := bank64 h (by decide)
  have hG : Register.__GIC_Pending.get t.regs = Register.__GIC_Pending.get s.regs := by
    have e := congrArg (fun q : Regs => q.bank_Option_InterruptID .__GIC_Pending)
      (cp h (l := .bOption_InterruptID .__GIC_Pending) (by decide))
    simpa [Loc.copy] using e.symm
  simp only [IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend, hH, hG]

theorem BookKeep.profInv :
    IsaWitness.Forms.TwoRun.ProfInv t.regs ↔ IsaWitness.Forms.TwoRun.ProfInv s.regs := by
  have hB : t.regs.PSTATE.BTYPE = s.regs.PSTATE.BTYPE := h.pstate .BTYPE (by decide)
  simp only [IsaWitness.Forms.TwoRun.ProfInv, hB, h.featureAt]

theorem BookKeep.implParams :
    ImplementationParametersWellFormed t.regs ↔ ImplementationParametersWellFormed s.regs := by
  have h1 : Register.__max_implemented_sveveclen.get t.regs =
      Register.__max_implemented_sveveclen.get s.regs := bankInt h (by decide)
  have h2 : Register.__max_implemented_smeveclen.get t.regs =
      Register.__max_implemented_smeveclen.get s.regs := bankInt h (by decide)
  simp only [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, h1, h2,
    h.featureAt]

end facts

/-! ## The four bookkeeping writes -/

private theorem out_of_frames {fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g)
    (hsub : ∀ l, (∀ w ∈ bookFp, w.overlaps l = false) → ∀ w ∈ fp, w.overlaps l = false)
    (r : Regs) (l : Loc) (hl : ∀ w ∈ bookFp, w.overlaps l = false) : l.copy r (g r) = g r := by
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  exact hA.agree_of_frames fr (fun w hw => hsub l hl w hw) r l (List.mem_singleton_self l)

private theorem sub_of {fp : List Loc} (hfp : ∀ w ∈ fp, w ∈ bookFp) :
    ∀ l, (∀ w ∈ bookFp, w.overlaps l = false) → ∀ w ∈ fp, w.overlaps l = false :=
  fun l hl w hw => hl w (hfp w hw)

private theorem hde_pipeB (y : BitVec 32) (b : BitVec 2) :
    _get_EDSCR_Type_HDE (Sail.BitVec.updateSubrange (_update_EDSCR_Type_PipeAdv y 1#1) 30 29 b) =
      _get_EDSCR_Type_HDE y := by
  ext i hi
  match i, hi with
  | 0, _ =>
    simp (config := {decide := true}) [_get_EDSCR_Type_HDE, _update_EDSCR_Type_PipeAdv,
      Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

private theorem tda_pipeB (y : BitVec 32) (b : BitVec 2) :
    _get_EDSCR_Type_TDA (Sail.BitVec.updateSubrange (_update_EDSCR_Type_PipeAdv y 1#1) 30 29 b) =
      _get_EDSCR_Type_TDA y := by
  ext i hi
  match i, hi with
  | 0, _ =>
    simp (config := {decide := true}) [_get_EDSCR_Type_TDA, _update_EDSCR_Type_PipeAdv,
      Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

private theorem status_pipeB (y : BitVec 32) (b : BitVec 2) :
    _get_EDSCR_Type_STATUS
        (Sail.BitVec.updateSubrange (_update_EDSCR_Type_PipeAdv y 1#1) 30 29 b) =
      _get_EDSCR_Type_STATUS y := by
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp (config := {decide := true}) [_get_EDSCR_Type_STATUS, _update_EDSCR_Type_PipeAdv,
      Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

theorem bookKeep_pipeReg (s : State) : BookKeep s (setReg pipeReg () s) where
  out := out_of_frames pipe_frames (sub_of (by decide)) s.regs
  hde := by
    show _get_EDSCR_Type_HDE (Exception.edscrB (pipeReg.set () s.regs)) = _
    unfold Exception.edscrB
    exact hde_pipeB _ _
  tda := by
    show _get_EDSCR_Type_TDA (Exception.edscrB (pipeReg.set () s.regs)) = _
    unfold Exception.edscrB
    exact tda_pipeB _ _
  status := by
    show _get_EDSCR_Type_STATUS (Exception.edscrB (pipeReg.set () s.regs)) = _
    unfold Exception.edscrB
    exact status_pipeB _ _
  mem := rfl
  tags := rfl
  events := rfl

theorem bookKeep_fetchAddr (s : State) : BookKeep s { s with regs := fetchAddrSet s.regs } where
  out := out_of_frames fetchAddr_frames (sub_of (by decide)) s.regs
  hde := rfl
  tda := rfl
  status := rfl
  mem := rfl
  tags := rfl
  events := rfl

theorem fetchInstr_frames (gp : Option Bool) :
    Footprint.Frames fetchInstrFp (fun r => fetchInstrRegs r gp) := by
  intro r
  cases r
  cases gp <;>
  simp only [fetchInstrFp, fetchInstrRegs, Footprint.restore, List.foldl_cons, List.foldl_nil,
    Loc.copy, Register.__InstructionStep, Register.BTypeCompatible, Register.InGuardedPage,
    Regs.ref_Bool, IsaWitness.ModelIface.Step.TwoRun.rm_set_set,
    IsaWitness.Std.UserView.LocAlg.regmap_set_self] <;>
  (congr 1 <;> funext j <;> simp only [RegMap.set] <;> by_cases h1 : j = .InGuardedPage <;>
    by_cases h2 : j = .__InstructionStep <;> simp_all)

theorem bookKeep_fetchInstr (s : State) (gp : Option Bool) :
    BookKeep s { s with regs := fetchInstrRegs s.regs gp } where
  out := out_of_frames (fetchInstr_frames gp) (sub_of (by decide)) s.regs
  hde := by cases gp <;> rfl
  tda := by cases gp <;> rfl
  status := by cases gp <;> rfl
  mem := rfl
  tags := rfl
  events := rfl

theorem bookKeep_midState (w : BitVec 32) (u : State) (c : BitVec 4) :
    BookKeep u (midState w u c) where
  out := fun l hl => by
    have h1 := out_of_frames (midRest_frames w) (sub_of (by decide)) u.regs l hl
    have h2 := out_of_frames (cond_frames c) (sub_of (by decide)) (midRest w u.regs) l hl
    exact IsaWitness.Release.Export.CycleKeepsUser.agree_comp (ls := [l])
      (fun l' hl' => by simp at hl'; subst hl'; exact h1)
      (fun l' hl' => by simp at hl'; subst hl'; exact h2) l (List.mem_singleton_self l)
  hde := rfl
  tda := rfl
  status := rfl
  mem := rfl
  tags := rfl
  events := rfl

end IsaWitness.Release.TwoRun.CycleRegFrame
