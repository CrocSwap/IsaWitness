/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Statement
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3InterruptMain
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.VectorBits81
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserObserved
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.Top
/-! Reduction of `OnlySvc` to the fetch, taken-exception, and no-target retry cases. -/


@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.InstructionFacts

set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.Release.Export.SvcOnly

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

private theorem answers_same {α : Type} {q : SailM α} {s t : State} {v : α}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags)
    (he : t.events = s.events) (h : Debug.Answers q s v) : Debug.Answers q t v :=
  fun u hu => h u ⟨hu.1.trans hr, hu.2.1.trans hm, hu.2.2.1.trans ht, hu.2.2.2.trans he⟩

private theorem off_same {s t : State} (h : Debug.Off s) (hs : Drive.Same s t) :
    Debug.Off t :=
  ⟨hs.1 ▸ h.mdscr,
   ⟨let ⟨w, ha, h1, h2, h3⟩ := h.noHalt.edscr
    ⟨w, answers_same hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 ha, h1, h2, h3⟩,
    answers_same hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h.noHalt.edeccr,
    hs.1 ▸ h.noHalt.edecr⟩,
   answers_same hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h.speOff,
   hs.1 ▸ h.speIdle,
   hs.1 ▸ answers_same hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h.brbeOff⟩

private theorem cycleDraws_same (s : State) (hoff : Debug.Off s) :
    ∃ req s0, cycleDraws s = .ok req s0 ∧ Drive.Same s s0 := by
  obtain ⟨w, hw, _, _, hst⟩ := hoff.noHalt.edscr
  obtain ⟨u, hu, hsame⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u2, hu2, hsame2⟩ := hw u hsame
  have hH : ∃ u', Halted () s = .ok false u' ∧ Drive.Same s u' := by
    unfold Halted
    rcases hst with h1 | h2
    · refine ⟨u, ?_, hsame⟩
      simp only [bind, EStateM.bind, hu, h1, beq_self_eq_true, ite_true, pure, EStateM.pure,
        Bool.not_true]
    · refine ⟨u2, ?_, ⟨hsame2.1.trans hsame.1, hsame2.2.1.trans hsame.2.1,
        hsame2.2.2.1.trans hsame.2.2.1, hsame2.2.2.2.trans hsame.2.2.2⟩⟩
      simp only [bind, EStateM.bind, hu, h2, show (2#6 == 1#6) = false from rfl,
        Bool.false_eq_true, ite_false, hu2, beq_self_eq_true, pure, EStateM.pure, Bool.not_true]
  obtain ⟨u', hH, hsame'⟩ := hH
  unfold cycleDraws undefined_InterruptReq
  simp only [bind, EStateM.bind, undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
    EStateM.get, get, getThe, MonadStateOf.get, hH, pure, EStateM.pure]
  exact ⟨_, _, rfl, hsame'⟩

private theorem interruptCatch_taken (req : InterruptReq) (k : SailM Unit) {s0 t : State}
    (h : TakePendingInterrupts req s0 = .error (.User (.Error_ExceptionTaken ())) t) :
    interruptCatch req k s0 = .ok () t := by
  unfold interruptCatch
  simp only [sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, bind, EStateM.bind, h]
  rfl

/-- Reduce `OnlySvc` to the synchronous fetch, taken-exception, and no-target retry cases. -/
theorem onlySvc_of_cases (real : Type) [SailReal real] [SailReal.Laws real]
    (words : BitVec 32 → Prop)
    (hFetch : ∀ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
        (cls : ExceptionClass) (s4 tE : State) (drawn : __InstrEnc × BitVec 32),
      S3HypFullG fullInventory inv s c acc →
      ReachFetch s s4 drawn →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .error (.User (.Error_ExceptionTaken ())) tE →
      ExceptionOutcomeFrom fetchEntryFp cls s4 tE →
      SyncEnd tE t →
      t.regs.PSTATE.EL ≠ 0#2 →
      ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 21)
    (hTaken : ∀ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
        (cls : ExceptionClass) (sF sX sExec tE : State) (drawn : __InstrEnc × BitVec 32)
        (w : BitVec 32) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      S3HypFullG fullInventory inv s c acc →
      CfgScope s → WitnessedRetry inv s c acc →
      S3RunScope real @LandScopeQ357S inv s →
      words w → Exception.SvcDecode.IsSvcWord w = false →
      ReachExec s sF sX drawn w →
      ExecForm real inv w sX sExec d cs →
      (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) tE →
      ExceptionOutcomeTaken (takenWrites d.witness.effects.writes ++
        callWrites d.witness.effects.calls ++ [.bInt .SEE]) cls sX tE →
      SyncEnd tE t →
      t.regs.PSTATE.EL ≠ 0#2 →
      ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 21)
    (hRetry : ∀ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG fullInventory inv s c acc →
      CfgScope s → WitnessedRetry inv s c acc →
      NoTargetRetryV2 real inv s t →
      t.regs.PSTATE.EL ≠ 0#2 →
      ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 21) :
    Class21EntryIsSvc real words := by
  intro inv s t c acc H cfg wr scope hw hc nz vec ec
  obtain ⟨req, s0, hdraws, hsame⟩ := cycleDraws_same s H.ready.cfg.debugOff
  have hUser0 : Debug.UserCtx s0 :=
    { el0 := hsame.1 ▸ H.ready.el0
      aarch64 := hsame.1 ▸ H.ready.aarch64
      aa64el0 := hsame.1 ▸ H.ready.aa64el0
      noAArch32Above := hsame.1 ▸ H.ready.noAArch32Above
      securityEncoding := hsame.1 ▸ H.ready.securityEncoding
      pmuCounters := hsame.1 ▸ H.ready.census.pmuCounters }
  have hOff0 : Debug.Off s0 := off_same H.ready.cfg.debugOff hsame
  obtain ⟨entryCfg, noNmi, noTme, ras⟩ := H.intCfg
  have hEdscr0 : (Register._EDSCR.get s0.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
    rw [hsame.1]
    exact IsaWitness.ModelIface.Step.S3SyncEnd.Facts.edscrOk_of_off s H.ready.cfg.debugOff
  rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3InterruptMain.takePendingVector81
      s0 req hUser0 hOff0 (hsame.1 ▸ entryCfg) (hsame.1 ▸ noNmi) (hsame.1 ▸ noTme)
      (hsame.1 ▸ ras) hEdscr0 with
    ⟨s1, htpi, _⟩ | ⟨t', el, rec, off, htpi, hoff, _, _, hrec, _, _⟩
  · obtain ⟨t', htop, _, hcases, _, _⟩ :=
      s3_body_of_notTaken_proved (canon := fullInventory) real inv s c acc H cfg wr scope hdraws htpi
    have heq : t' = t := by
      have h := htop.symm.trans hc
      cases h
      rfl
    subst t'
    rcases hcases with hEL0 | ⟨cls, hSync⟩ | hRet
    · exact absurd hEL0 nz
    · cases hSync with
      | fetch cls s4 tE drawn hreach hseg hout hend =>
        exact absurd ec (hFetch inv s t c acc cls s4 tE drawn H hreach hseg hout hend nz)
      | undefined _ _ _ _ _ _ _ _ _ _ _ _ _ _ hout =>
        exact absurd ec (entryEsr_ne_svc hout (by decide) (by decide) (by decide))
      | taken cls sF sX sExec tE drawn w d cs hexec hform hrun hout hend =>
        have obs : Exception.SvcDecode.cycleA64Word s = some w :=
          IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserObserved.word_of_reach
            H.ready.aarch64 H.hnoReset H.ready.cfg.debugOff H.ready.cfg.cycleReady.edesrZero hexec
        cases hsvc : Exception.SvcDecode.IsSvcWord w with
        | false =>
          exact absurd ec (hTaken inv s t c acc cls sF sX sExec tE drawn w d cs H cfg wr scope
            (hw w obs) hsvc hexec hform hrun hout hend nz)
        | true =>
          simp [Boundary.cycleSvcWord, obs, hsvc]
    · exact absurd ec (hRetry inv s t c acc H cfg wr hRet nz)
  · have htop : (__TopLevel (real := real) () : SailM Unit) s = .ok () t' := by
      rw [IsaWitness.Export.S3V2Surge.topLevel_eq real s H.ready.cfg.debugOff]
      simp only [bind, EStateM.bind, hdraws]
      exact interruptCatch_taken req _ htpi
    have heq : t' = t := by
      have h := htop.symm.trans hc
      cases h
      rfl
    subst t'
    have hoff' : off = 0x80 ∨ off = 0x100 ∨ off = 0x180 := by
      rcases hoff with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hbits :=
      IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.VectorBits81.receiptBits81
        hrec hoff'
    rw [vec] at hbits
    rcases hoff' with rfl | rfl | rfl <;> exact absurd hbits (by decide)


end IsaWitness.Release.Export.SvcOnly
