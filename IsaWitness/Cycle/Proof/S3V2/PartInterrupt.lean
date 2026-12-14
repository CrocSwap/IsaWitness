/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Arch.Interface.S3Interrupt
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

/-!
# S3 Part (a1): `PartInterrupt` (D971)

Discharges `S3V2F.s3_partInterrupt` by composing `cycleDraws` (which preserves
`regs`, `mem`, `tags`, `events`) with
`Arch.S3Interrupt.Facts.takePendingInterrupts_transported_arch`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.PartInterrupt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception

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
    · refine ⟨u2, ?_, ⟨hsame2.1.trans hsame.1, hsame2.2.1.trans hsame.2.1, hsame2.2.2.1.trans
      hsame.2.2.1, hsame2.2.2.2.trans hsame.2.2.2⟩⟩
      simp only [bind, EStateM.bind, hu, h2, show (2#6 == 1#6) = false from rfl,
        Bool.false_eq_true, ite_false, hu2, beq_self_eq_true, pure, EStateM.pure, Bool.not_true]
  obtain ⟨u', hH, hsame'⟩ := hH
  unfold cycleDraws undefined_InterruptReq
  simp only [bind, EStateM.bind, PreSail.undefined_bool_at, PreSail.chooseAt,
    EStateM.get, get, getThe, MonadStateOf.get, hH, pure, EStateM.pure]
  exact ⟨_, _, rfl, hsame'⟩

private theorem interruptCatch_taken (req : InterruptReq) (k : SailM Unit) {s0 t : State}
    (h : TakePendingInterrupts req s0 = .error (.User (.Error_ExceptionTaken ())) t) :
    interruptCatch req k s0 = .ok () t := by
  unfold interruptCatch
  simp only [sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, bind, EStateM.bind, h]
  rfl

/-- Discharge of `S3V2Top.Facts.s3_partInterrupt` via `Arch.S3Interrupt.Facts` and
`Step.S3SyncEnd.Facts`. -/
theorem s3_partInterrupt_proved
    [hInt : IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [hSync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon : InventoryWitnesses} :
    S3V2F.s3_partInterrupt canon := by
  intro inv s c acc H
  obtain ⟨req, s0, hdraws, hsame⟩ := cycleDraws_same s H.ready.cfg.debugOff
  refine ⟨req, s0, hdraws, ?_⟩
  have hUser0 : Debug.UserCtx s0 :=
    { el0 := hsame.1 ▸ H.ready.el0
      aarch64 := hsame.1 ▸ H.ready.aarch64
      aa64el0 := hsame.1 ▸ H.ready.aa64el0
      noAArch32Above := hsame.1 ▸ H.ready.noAArch32Above
      securityEncoding := hsame.1 ▸ H.ready.securityEncoding
      pmuCounters := hsame.1 ▸ H.ready.census.pmuCounters }
  have hOff0 : Debug.Off s0 := off_same H.ready.cfg.debugOff hsame
  obtain ⟨entryCfg, noNmi, noTme, ras⟩ := H.intCfg
  have hEdscr0 : (Register._EDSCR.get s0.regs).extractLsb' 0 6 ∈
      ([1#6, 2#6] : List (BitVec 6)) := by
    rw [hsame.1]
    exact hSync.edscrOk_of_off s H.ready.cfg.debugOff
  rcases hInt.takePendingInterrupts_transported_arch s0 req hUser0 hOff0
      (hsame.1 ▸ entryCfg) (hsame.1 ▸ noNmi) (hsame.1 ▸ noTme) (hsame.1 ▸ ras) hEdscr0 with
    ⟨s1, htpi, _⟩ | ⟨t, el, rec, off, htpi, hkind, hel, helT, hrec0, hnoFar, hEdscrT⟩
  · exact Or.inr ⟨s1, htpi⟩
  · let cls := ExceptionClass.ofException rec.exceptype
    have hcls : cls = .irq ∨ cls = .fiq ∨ cls = .serror := by
      rcases hkind with h | h | h
      · exact Or.inl (by simp [cls, h]; rfl)
      · exact Or.inr (Or.inl (by simp [cls, h]; rfl))
      · exact Or.inr (Or.inr (by simp [cls, h]; rfl))
    refine Or.inl (fun k => ⟨t, interruptCatch_taken req k htpi, cls, hcls, ?_, hEdscrT⟩)
    have helNe : el ≠ 0#2 := by
      rcases hel with rfl | rfl | rfl <;> decide
    refine ⟨el, rec, s.regs._PC, off, hel, rfl, helT, ?_,
      fun hf => by rw [hnoFar] at hf; cases hf⟩
    obtain ⟨q, d, hq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrec0
    refine ⟨q, d, ?_, ?_, h2, ?_, h4, h5, ?_, h7.trans hsame.2.1, h8.trans hsame.2.2.1⟩
    · exact hInt.reads_transport_same q el rec off helNe s0 s H.ready.aarch64 hsame.1 hq
    · rwa [hsame.1] at h1
    · rwa [hsame.1] at h3
    · rwa [hsame.1] at h6

end IsaWitness.Cycle.Proof.S3V2.PartInterrupt
