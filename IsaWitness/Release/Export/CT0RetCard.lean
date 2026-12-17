/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CT0AluCard
public import IsaWitness.Release.TwoRun.RetWordP
public import IsaWitness.Release.TwoRun.RetFrameKeep
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.TwoRun.RetWordWitness
public import IsaWitness.Release.TwoRun.RetBrbeF

/-!
# `IsaWitness.Release.Export.CT0RetCard`: the CT0 card's RET-word interface (D2122, G2 (B))

Real declarations of what the CT0 card's RET word (word 34) cites, under one card row (boss
07:24Z, option (B); the card gate attributes a constant to its declaring module, so `export`
aliases do not count). Every definition here is the internal one by `rfl`, so no copy can drift
(`retFp_eq`, `retFrame_iff`, `retStepInv_iff`, `brbeOffR_iff`, `speReads_eq`):

* `retFp`, `RetFrame`, `RetStepInv` (`Release.TwoRun.RetWord`), `BrbeOffR`
  (`ModelIface.Arch.BranchProfOff`), `speReads` (`UserView.SpeQuery`);
* `RetFrame`'s single-run facts: `RetFrame.{mem, off, user, btt, edesrZero, emulatorOff}`,
  `retFrame_{featureAt, implParams, census, profInv, quietPend, brbeOffR, pstate}`, the seven
  `retFrame_bank*` (a bank entry off `retFp` is kept) and `retFrame_viewKeep` (to
  `CT0AluCard.ViewKeep`);
* `RetStepInv.of_parts` and `retWord_spairP` (E-ret: the RET word's decode pairing at a public
  set `P`).

The model's class instances are resolved here (`SveV1Closed`, `SveV1.stepSupplier`), so no
statement has a class binder but `SailReal`/`SailReal.Laws`. Debt (reviewer-2): retire for
`export` aliases once the card gate reads aliases. Not a CT0 claim.
-/

@[expose] public section
namespace IsaWitness.Release.Export.CT0RetCard
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std.UserView (StepReady)
set_option autoImplicit false

/-! ## Definitions (each the internal one by `rfl`) -/

/-- RET's write footprint (`Release.TwoRun.RetWord.retFp`). -/
def retFp : Footprint := TwoRun.RetWord.retFp
theorem retFp_eq : retFp = TwoRun.RetWord.retFp := rfl

/-- A single-run RET step's frame (`Release.TwoRun.RetWord.RetFrame`). -/
def RetFrame (s t : State) : Prop := TwoRun.RetWord.RetFrame s t
theorem retFrame_iff {s t : State} : RetFrame s t ↔ TwoRun.RetWord.RetFrame s t := Iff.rfl

/-- The RET word's closure record (`Release.TwoRun.RetWord.RetStepInv`). -/
def RetStepInv (I : State → Prop) : Prop := TwoRun.RetWord.RetStepInv I
theorem retStepInv_iff {I : State → Prop} : RetStepInv I ↔ TwoRun.RetWord.RetStepInv I :=
  Iff.rfl

/-- BRBE recording off at EL0 (`ModelIface.Arch.BranchProfOff.BrbeOffR`). -/
def BrbeOffR (r : Regs) : Prop := IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR r
theorem brbeOffR_iff {r : Regs} :
    BrbeOffR r ↔ IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR r := Iff.rfl

/-- The SPE query's reads (`UserView.SpeQuery.speReads`). -/
def speReads : List Loc := IsaWitness.Std.UserView.SpeQuery.speReads
theorem speReads_eq : speReads = IsaWitness.Std.UserView.SpeQuery.speReads := rfl

/-! ## `RetFrame`'s single-run facts -/

section frame
variable {s t : State}

theorem RetFrame.mem (h : RetFrame s t) : t.mem = s.mem := TwoRun.RetWord.RetFrame.mem h
theorem RetFrame.off (h : RetFrame s t) : Debug.Off t := TwoRun.RetWord.RetFrame.off h
theorem RetFrame.user (h : RetFrame s t) : Debug.UserCtx t := TwoRun.RetWord.RetFrame.user h
theorem RetFrame.btt (h : RetFrame s t) : IsaWitness.Std.UserView.BttNotReset t.regs :=
  TwoRun.RetWord.RetFrame.btt h
theorem RetFrame.edesrZero (h : RetFrame s t) : EdesrZero t.regs :=
  TwoRun.RetWord.RetFrame.edesrZero h
theorem RetFrame.emulatorOff (h : RetFrame s t) : EmulatorTerminationOff t.regs :=
  TwoRun.RetWord.RetFrame.emulatorOff h

theorem retFrame_featureAt (h : RetFrame s t) (f : Feature) :
    featureAt t.regs f = featureAt s.regs f :=
  TwoRun.RetWord.retFrame_featureAt h f
theorem retFrame_implParams (h : RetFrame s t) :
    ImplementationParametersWellFormed t.regs ↔ ImplementationParametersWellFormed s.regs :=
  TwoRun.RetWord.retFrame_implParams h
theorem retFrame_census (h : RetFrame s t) : CensusReady t.regs ↔ CensusReady s.regs :=
  TwoRun.RetWord.retFrame_census h
theorem retFrame_profInv (h : RetFrame s t) :
    IsaWitness.Forms.TwoRun.ProfInv t.regs ↔ IsaWitness.Forms.TwoRun.ProfInv s.regs :=
  TwoRun.RetWord.retFrame_profInv h
theorem retFrame_quietPend (h : RetFrame s t) :
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend t.regs ↔
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs :=
  TwoRun.RetWord.retFrame_quietPend h
theorem retFrame_brbeOffR (h : RetFrame s t) : BrbeOffR t.regs ↔ BrbeOffR s.regs :=
  TwoRun.RetWord.retFrame_brbeOffR h
theorem retFrame_pstate (h : RetFrame s t) : t.regs.PSTATE = s.regs.PSTATE :=
  TwoRun.RetWord.retFrame_pstate h

theorem retFrame_bank64 (h : RetFrame s t) (k : Bank_BitVec_64)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBitVec_64 k) = false) :
    t.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k :=
  TwoRun.RetWord.retFrame_bank64 h k hk

theorem retFrame_bank32 (h : RetFrame s t) (k : Bank_BitVec_32)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBitVec_32 k) = false) :
    t.regs.bank_BitVec_32 k = s.regs.bank_BitVec_32 k :=
  TwoRun.RetWord.retFrame_bank32 h k hk

theorem retFrame_bank128 (h : RetFrame s t) (k : Bank_BitVec_128)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBitVec_128 k) = false) :
    t.regs.bank_BitVec_128 k = s.regs.bank_BitVec_128 k :=
  TwoRun.RetWord.retFrame_bank128 h k hk

theorem retFrame_bankVB32 (h : RetFrame s t) (k : Bank_Vector_Bool_32)
    (hk : ∀ w ∈ retFp, w.overlaps (.bVector_Bool_32 k) = false) :
    t.regs.bank_Vector_Bool_32 k = s.regs.bank_Vector_Bool_32 k :=
  TwoRun.RetWord.retFrame_bankVB32 h k hk

theorem retFrame_bankIntId (h : RetFrame s t) (k : Bank_Option_InterruptID)
    (hk : ∀ w ∈ retFp, w.overlaps (.bOption_InterruptID k) = false) :
    t.regs.bank_Option_InterruptID k = s.regs.bank_Option_InterruptID k :=
  TwoRun.RetWord.retFrame_bankIntId h k hk

theorem retFrame_bankSignal (h : RetFrame s t) (k : Bank_Signal)
    (hk : ∀ w ∈ retFp, w.overlaps (.bSignal k) = false) :
    t.regs.bank_Signal k = s.regs.bank_Signal k :=
  TwoRun.RetWord.retFrame_bankSignal h k hk

theorem retFrame_bankBool (h : RetFrame s t) (k : Bank_Bool)
    (hk : ∀ w ∈ retFp, w.overlaps (.bBool k) = false) :
    t.regs.bank_Bool k = s.regs.bank_Bool k :=
  TwoRun.RetWord.retFrame_bankBool h k hk

/-- The EL0 views are kept by a RET step. -/
theorem retFrame_viewKeep (h : RetFrame s t) : CT0AluCard.ViewKeep s t :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
  CT0AluCard.ViewKeep.ofInt (TwoRun.RetWord.retFrame_viewKeep h)

end frame

/-! ## E-ret -/

/-- A RET closure record from its parts. -/
theorem RetStepInv.of_parts {I : State → Prop}
    (hkeep : ∀ s t, I s → RetFrame s t → I t)
    (off : ∀ s, I s → Debug.Off s) (user : ∀ s, I s → Debug.UserCtx s)
    (emu : ∀ s, I s → EmulatorTerminationOff s.regs) (edesr : ∀ s, I s → EdesrZero s.regs)
    (btt : ∀ s, I s → IsaWitness.Std.UserView.BttNotReset s.regs)
    (prof : ∀ s, I s → IsaWitness.Forms.TwoRun.ProfInv s.regs)
    (brbe : ∀ s, I s → BrbeOffR s.regs)
    (impl : ∀ s, I s → ImplementationParametersWellFormed s.regs)
    (census : ∀ s, I s → CensusReady s.regs) : RetStepInv I :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  TwoRun.RetWord.RetStepInv.of_parts hkeep off user emu edesr btt prof brbe impl census

/-- **E-ret.** The RET word's decode pairing at a public set `P`, from the closure record and
`SEE = -1` at the start. -/
theorem retWord_spairP {er : Event → Event} {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} {P : List Loc} {pubMem : Nat → Prop} {R : State → Prop}
    (x : Impl.Forms.Branch.RET.data.Fields) (hI : RetStepInv I)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1)
    (hf : Loc.field .FeatureImpl ∈ P) (hpc : Loc.field ._PC ∈ P)
    (hvl : ∀ l ∈ P, isVlow l = false)
    (hrn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ P)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P)
    (hspe : ∀ l ∈ speReads, l ∈ P) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ P)
    (hamb : ∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :
    SPairM er ⟨aluLab P pubMem, fun s => I s ∧ R s⟩ ⟨aluLab P pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab P pubMem, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
  haveI := IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
  haveI := IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
  TwoRun.RetWord.retWord_spairP x hI hR hf hpc hvl hrn hbr hspe hpm hamb

/-! ## E-ret with BRBE absent (D2049 (2), option (b))

`RetBrbeF`: the RET pairing at `ProfInv ∧ SpeOffR ∧ FEAT_BRBE = false`. The model calls
`BRBEBranch` only when `HaveBRBExt ()` (`FEAT_BRBE`) holds, so the card needs no
`MDCR_EL3.SBRBE` fact. `FEAT_BRBE = false` is the chip premise `CycleInterruptEntryConfig`
(`EntryLivenessConfig`). -/

/-- The RET closure record with BRBE absent (`Release.TwoRun.RetBrbeF.RetStepInvF`). -/
def RetStepInvF (I : State → Prop) : Prop := TwoRun.RetBrbeF.RetStepInvF I
theorem retStepInvF_iff {I : State → Prop} :
    RetStepInvF I ↔ TwoRun.RetBrbeF.RetStepInvF I :=
  Iff.rfl

/-- A RET closure record (BRBE absent) from its parts. -/
theorem RetStepInvF.of_parts {I : State → Prop}
    (hkeep : ∀ s t, I s → RetFrame s t → I t)
    (off : ∀ s, I s → Debug.Off s) (user : ∀ s, I s → Debug.UserCtx s)
    (emu : ∀ s, I s → EmulatorTerminationOff s.regs) (edesr : ∀ s, I s → EdesrZero s.regs)
    (btt : ∀ s, I s → IsaWitness.Std.UserView.BttNotReset s.regs)
    (prof : ∀ s, I s → IsaWitness.Forms.TwoRun.ProfInv s.regs)
    (brbe : ∀ s, I s → featureAt s.regs .FEAT_BRBE = false)
    (impl : ∀ s, I s → ImplementationParametersWellFormed s.regs)
    (census : ∀ s, I s → CensusReady s.regs) : RetStepInvF I :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  TwoRun.RetBrbeF.RetStepInvF.of_parts hkeep off user emu edesr btt prof brbe impl census

/-- **E-ret, BRBE absent.** The RET word's decode pairing at a public set `P`, from the record
with `FEAT_BRBE = false` and `SEE = -1` at the start. -/
theorem retWord_spairPF {er : Event → Event} {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} {P : List Loc} {pubMem : Nat → Prop} {R : State → Prop}
    (x : Impl.Forms.Branch.RET.data.Fields) (hI : RetStepInvF I)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1)
    (hf : Loc.field .FeatureImpl ∈ P) (hpc : Loc.field ._PC ∈ P)
    (hvl : ∀ l ∈ P, isVlow l = false)
    (hrn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ P)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P)
    (hspe : ∀ l ∈ speReads, l ∈ P) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ P)
    (hamb : ∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :
    SPairM er ⟨aluLab P pubMem, fun s => I s ∧ R s⟩ ⟨aluLab P pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab P pubMem, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
  haveI := IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
  haveI := IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
  TwoRun.RetBrbeF.retWord_spairPF x hI hR hf hpc hvl hrn hbr hspe hpm hamb

/-! ## D2049 witnesses (D2189 registry, `tools/d2049-witnesses.tsv`)

Every hypothesis above is met at the CT0 example (`LtbCt0Witness.stK`, `RetWordWitness`): the
step-start `SEE` reset `stK true` to `st0 true` is a `RetFrame` step; the record is `RetBase`
(`retBase_stepInv`), whose per-state facts give each part of `RetStepInv.of_parts`. -/

section witness
open IsaWitness.Release.TwoRun.RetWordWitness
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal

/-- A real step: the step-start `SEE` reset from the CT0 example state `stK true` to `st0 true`
(the start state of word 34's `RET X30`, `RetWordWitness.retBase_st0`) is a `RetFrame` step. -/
theorem retFrame_witness : ∃ s t, RetFrame s t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
  refine ⟨IsaWitness.Release.Export.LtbCt0Witness.stK true, st0 true, ?_, ?_, ?_⟩
  · dsimp only [st0]
  · dsimp only [st0]
    exact IsaWitness.ModelIface.Step.Export.GprsScope.stepReady_See _ (-1) (retBase_stK true).1
  · dsimp only [st0]
    exact RestoreComposeMono.Facts.restore_frame_mono
      (A := [.bInt .SEE]) (by decide)
      (IsaWitness.Release.Export.CycleKeepsUser.seeSet_restore (-1) _)

/-- `retFrame_bank64`'s hypotheses: a real RET step, a `Bank_BitVec_64` entry off `retFp`. -/
theorem retFrame_bank64_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_BitVec_64, ∀ w ∈ retFp, w.overlaps (.bBitVec_64 k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .MDCR_EL3, by decide⟩

/-- `retFrame_bank32`'s hypotheses: a real RET step, a `Bank_BitVec_32` entry off `retFp`. -/
theorem retFrame_bank32_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_BitVec_32, ∀ w ∈ retFp, w.overlaps (.bBitVec_32 k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .GICC_CTLR, by decide⟩

/-- `retFrame_bank128`'s hypotheses: a real RET step, a `Bank_BitVec_128` entry off `retFp`. -/
theorem retFrame_bank128_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_BitVec_128, ∀ w ∈ retFp, w.overlaps (.bBitVec_128 k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, ._VTTBR_EL2, by decide⟩

/-- `retFrame_bankVB32`'s hypotheses: a real RET step, a `Bank_Vector_Bool_32` entry off `retFp`. -/
theorem retFrame_bankVB32_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_Vector_Bool_32, ∀ w ∈ retFp, w.overlaps (.bVector_Bool_32 k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .SPESampleCounterPending, by decide⟩

/-- `retFrame_bankIntId`'s hypotheses: a real RET step, a `Bank_Option_InterruptID` entry off
`retFp`. -/
theorem retFrame_bankIntId_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_Option_InterruptID, ∀ w ∈ retFp, w.overlaps (.bOption_InterruptID k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .__GIC_Pending, by decide⟩

/-- `retFrame_bankSignal`'s hypotheses: a real RET step, a `Bank_Signal` entry off `retFp`. -/
theorem retFrame_bankSignal_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_Signal, ∀ w ∈ retFp, w.overlaps (.bSignal k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .RTPIDEN, by decide⟩

/-- `retFrame_bankBool`'s hypotheses: a real RET step, a `Bank_Bool` entry off `retFp`. -/
theorem retFrame_bankBool_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_Bool, ∀ w ∈ retFp, w.overlaps (.bBool k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .InGuardedPage, by decide⟩

/-- `RetStepInv.of_parts`'s hypotheses, at the readiness base `RetBase`. -/
theorem retStepInv_of_parts_witness :
    ∃ I : State → Prop, (∀ s t, I s → RetFrame s t → I t) ∧ (∀ s, I s → Debug.Off s) ∧
      (∀ s, I s → Debug.UserCtx s) ∧ (∀ s, I s → EmulatorTerminationOff s.regs) ∧
      (∀ s, I s → EdesrZero s.regs) ∧
      (∀ s, I s → IsaWitness.Std.UserView.BttNotReset s.regs) ∧
      (∀ s, I s → IsaWitness.Forms.TwoRun.ProfInv s.regs) ∧ (∀ s, I s → BrbeOffR s.regs) ∧
      (∀ s, I s → ImplementationParametersWellFormed s.regs) ∧
      (∀ s, I s → CensusReady s.regs) :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
  ⟨TwoRun.RetWord.RetBase, TwoRun.RetWord.retBase_stepInv.keep, fun _ h => h.1.off,
    fun _ h => h.1.user, fun _ h => h.1.cycle.emulatorOff, fun _ h => h.1.cycle.edesrZero,
    fun _ h => h.1.btt, fun _ h => h.2.1.1, fun _ h => h.2.1.2.2, fun _ h => h.2.2.1,
    fun _ h => h.2.2.2⟩

/-- `retWord_spairP`'s hypotheses at every `real`: the record `RetBase`, `R := SEE = -1`, the
public set `cyclePubP`, and word 34's `RET X30` (`retX`). Nothing here depends on `real`. -/
theorem retWord_spairP_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (_er : Event → Event) (I : State → Prop) (P : List Loc) (_pubMem : Nat → Prop)
        (R : State → Prop) (x : Impl.Forms.Branch.RET.data.Fields),
        RetStepInv I ∧ (∀ s, R s → Register.SEE.get s.regs = -1) ∧
        Loc.field .FeatureImpl ∈ P ∧ Loc.field ._PC ∈ P ∧ (∀ l ∈ P, isVlow l = false) ∧
        (∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ P) ∧
        (∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P) ∧ (∀ l ∈ speReads, l ∈ P) ∧
        Loc.bBitVec_64 .PMSIDR_EL1 ∈ P ∧ (∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :=
  fun {_} _ _ =>
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
  have j := TwoRun.cyclePubP_joint
  ⟨id, TwoRun.RetWord.RetBase, TwoRun.cyclePubP, fun _ => True,
    fun s => Register.SEE.get s.regs = -1, TwoRun.retX,
    TwoRun.RetWord.retBase_stepInv, fun _ h => h, by decide, by decide, j.2.2.2.2.2.1,
    fun _ => by decide +revert, by decide, j.2.2.2.2.2.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2.2.2.2.2.2,
    j.2.2.1⟩

/-- The readiness base with BRBE absent, a RET closure record (BRBE absent). -/
theorem retBaseF_stepInvF :
    RetStepInvF (fun s => TwoRun.RetWord.RetBase s ∧ featureAt s.regs .FEAT_BRBE = false) :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
  ⟨fun s t h hf => ⟨TwoRun.RetWord.retBase_stepInv.keep s t h.1 hf,
      (TwoRun.RetWord.retFrame_featureAt hf _).trans h.2⟩,
    fun _ h => h.1.1, fun _ h => ⟨h.1.2.1.1, h.1.2.1.2.1, h.2⟩, fun _ h => h.1.2.2.1,
    fun _ h => h.1.2.2.2⟩

/-- `RetStepInvF.of_parts`'s hypotheses, at the readiness base with BRBE absent. -/
theorem retStepInvF_of_parts_witness :
    ∃ I : State → Prop, (∀ s t, I s → RetFrame s t → I t) ∧ (∀ s, I s → Debug.Off s) ∧
      (∀ s, I s → Debug.UserCtx s) ∧ (∀ s, I s → EmulatorTerminationOff s.regs) ∧
      (∀ s, I s → EdesrZero s.regs) ∧
      (∀ s, I s → IsaWitness.Std.UserView.BttNotReset s.regs) ∧
      (∀ s, I s → IsaWitness.Forms.TwoRun.ProfInv s.regs) ∧
      (∀ s, I s → featureAt s.regs .FEAT_BRBE = false) ∧
      (∀ s, I s → ImplementationParametersWellFormed s.regs) ∧
      (∀ s, I s → CensusReady s.regs) :=
  ⟨_, retBaseF_stepInvF.keep, fun _ h => h.1.1.off, fun _ h => h.1.1.user,
    fun _ h => h.1.1.cycle.emulatorOff, fun _ h => h.1.1.cycle.edesrZero, fun _ h => h.1.1.btt,
    fun _ h => h.1.2.1.1, fun _ h => h.2, fun _ h => h.1.2.2.1, fun _ h => h.1.2.2.2⟩

/-- The CT0 example state meets the BRBE-absent base: `FEAT_BRBE = false` is its chip premise
(`CycleInterruptEntryConfig`), not a register choice. -/
theorem retBaseF_stK (k : Bool) :
    TwoRun.RetWord.RetBase (IsaWitness.Release.Export.LtbCt0Witness.stK k) ∧
      featureAt (IsaWitness.Release.Export.LtbCt0Witness.stK k).regs .FEAT_BRBE = false :=
  ⟨retBase_stK k, (IsaWitness.Release.Export.LtbCt0Witness.chip k).intCfg.1.2.2.2.2.2.2.1⟩

/-- `retWord_spairPF`'s hypotheses at every `real`: the BRBE-absent base, `R := SEE = -1`,
`cyclePubP`, `retX`. -/
theorem retWord_spairPF_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (_er : Event → Event) (I : State → Prop) (P : List Loc) (_pubMem : Nat → Prop)
        (R : State → Prop) (x : Impl.Forms.Branch.RET.data.Fields),
        RetStepInvF I ∧ (∀ s, R s → Register.SEE.get s.regs = -1) ∧
        Loc.field .FeatureImpl ∈ P ∧ Loc.field ._PC ∈ P ∧ (∀ l ∈ P, isVlow l = false) ∧
        (∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ P) ∧
        (∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P) ∧ (∀ l ∈ speReads, l ∈ P) ∧
        Loc.bBitVec_64 .PMSIDR_EL1 ∈ P ∧ (∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :=
  fun {_} _ _ =>
  have j := TwoRun.cyclePubP_joint
  ⟨id, _, TwoRun.cyclePubP, fun _ => True,
    fun s => Register.SEE.get s.regs = -1, TwoRun.retX,
    retBaseF_stepInvF, fun _ h => h, by decide, by decide, j.2.2.2.2.2.1,
    fun _ => by decide +revert, by decide, j.2.2.2.2.2.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2.2.2.2.2.2,
    j.2.2.1⟩

end witness

end IsaWitness.Release.Export.CT0RetCard
