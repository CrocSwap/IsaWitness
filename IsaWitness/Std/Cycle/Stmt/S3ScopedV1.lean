/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Outcome

/-!
# `IsaWitness.Std.Cycle.Stmt.S3ScopedV1`: the run-scoped whole-cycle S3 (interface v1, decision 220)

The whole-cycle S3 (`S3ClassifiedA`: `S3Hyp → S3Conclusion`) for the runs inside a call scope `S`:
the executed case program meets `S` at every call (`S3RunScope`). It is assembled from the S3 parts with the
run-scoped taken part `PartTakenScopedBy S` (the land theorem `s3_partTaken_final_scoped` proves it for
`S = LandScopeQ`) in place of `PartTaken`. Every other part is the unchanged `S3Parts` field and stays an explicit
hypothesis until L1 closes it.

* `S3RunScope real S inv s`: every case program the cycle from `s` executes meets `S` at every call.
* `S3ClassifiedScoped S`: `S3Hyp → S3RunScope → S3Conclusion`.
* `S3PartsScoped S`: the `S3Parts` fields with `taken : PartTakenScopedBy S`.
* `s3ClassifiedScoped_of_parts`: the assembly (plumbing; the proof of `s3Classified_of_parts`).
* `S3ClassifiedLandV1 := S3ClassifiedScoped LandScopeQ`: the instance L6 uses.

Versioning: this is interface v1. A change to any statement here is a new module `S3ScopedV2`, not an edit.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

public section

/-- The executed case program of every cycle run from `s` meets the call scope `S` at every call. -/
def S3RunScope (real : Type) [SailReal real] (S : ∀ {α : Type}, State → Call α → Prop) (inv : InventoryWitnesses)
    (s : State) : Prop :=
  ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    (cs.prog real d.fields).CallArgs S (fun _ => True)

/-- **The run-scoped whole-cycle S3** (interface v1): `S3Hyp` and the run scope give the signed conclusion. -/
def S3ClassifiedScoped (S : ∀ {α : Type}, State → Call α → Prop) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State)
    (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc → S3RunScope real S inv s →
      S3Conclusion real inv s c acc

/-- The S3 parts with the run-scoped taken part. -/
structure S3PartsScoped (S : ∀ {α : Type}, State → Call α → Prop) : Prop where
  interrupt : PartInterrupt
  prefix_ : PartPrefix
  fetch : PartFetch
  mid : PartMid
  readyExec : PartReadyExec
  seeRetry : PartSeeRetry
  formEnd : PartFormEnd
  undefined : PartUndefined
  taken : PartTakenScopedBy S
  retire : PartRetire

/-- The instance L6 uses: the land theorem's scope. -/
abbrev S3ClassifiedLandV1 : Prop := S3ClassifiedScoped @LandScopeQ

/-- **S3, run-scoped, from its parts** (decision 220; plumbing: the proof of `s3Classified_of_parts` with the scoped
taken part fed the run-scope hypothesis). -/
theorem s3ClassifiedScoped_of_parts {S : ∀ {α : Type}, State → Call α → Prop} (P : S3PartsScoped S) :
    S3ClassifiedScoped S := by
  intro real _ _ inv s c acc H hS
  refine (s3Conclusion_iff real inv s c acc).2 ?_
  have hoff : Debug.Off s := H.ready.cfg.debugOff
  let AllFault : Prop := ∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
    s.regs._PC).alts, alt.outcome = .fault k lvl
  suffices hmain : ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ CycleOutcome real inv s t ∧
      (AllFault → ∃ cls, CycleExc real inv s t cls ∧
        (cls = .instrAbort ∨ cls = .alignment ∨ cls = .irq ∨ cls = .fiq ∨ cls = .serror)) ∧ EdscrOk t by
    obtain ⟨t, hrun, rest⟩ := hmain
    exact ⟨fun err t' h => (by rw [hrun] at h; cases h), t, hrun, rest⟩
  obtain ⟨req, s0, hdraws, hint⟩ := P.interrupt inv s c acc H
  rcases hint with htaken | ⟨s1, htpi⟩
  · -- a pending interrupt is taken
    obtain ⟨t, hcatch, cls, hcls, hout, hed⟩ := htaken (do resetCheck; (userBody (real := real) : SailM Unit))
    have hex : CycleExc real inv s t cls := Or.inl ⟨hcls, hout⟩
    refine ⟨t, ?_, .exc cls hex, fun _ => ⟨cls, hex, ?_⟩, hed⟩
    · rw [topLevel_eq real s hoff]
      simp only [bind, EStateM.bind, hdraws]
      exact hcatch
    · rcases hcls with h | h | h <;> simp [h]
  · -- no interrupt: the user body
    obtain ⟨s2, drawn, s3, s4, hreset, hpre, hfa⟩ := P.prefix_ inv s c acc H req s0 s1 hdraws htpi
    have hreach : ReachFetch s s4 drawn := ⟨req, s0, s1, s2, s3, hdraws, htpi, hreset, hpre, hfa⟩
    obtain ⟨hfetch, hnoOk⟩ := P.fetch inv s c acc H s4 drawn hreach
    rcases hfetch with ⟨alt, halt, pa, a, g, p, sF, sF0, hout, hF, hF0⟩ | ⟨tE, t, cls, hF, hexc, hend, hed, hcls⟩
    · -- the fetch returns a word
      obtain ⟨w, hw⟩ : ∃ w, w = altWord s c alt pa := ⟨_, rfl⟩
      rw [← hw] at hF hF0
      obtain ⟨d0, hclass0⟩ := classify_of_word inv w (hw ▸ H.classified alt halt pa a g p hout)
        (hw ▸ H.witnessed alt halt pa a g p hout)
      obtain ⟨sX, hmid⟩ := P.mid inv s c acc H s4 drawn w sF hreach hF
      have hexec : ReachExec s sF sX drawn w := ⟨s4, hreach, hF, hmid⟩
      obtain ⟨hUR0, hnoHalt0, hCER0, hMem0⟩ := P.readyExec inv s c acc H sF sX drawn w d0 hexec hclass0
      obtain ⟨c0, hc0, hctx0, hDE0⟩ := s3_decodeExecute_of_classify real inv w d0 hclass0 sX hUR0 hnoHalt0
      have hnoLdxp : LdxpOverlap128Word w = false := hw ▸ H.noLdxpDefect alt halt pa a g p hout
      have hnotFault : ¬ AllFault := fun hall => hnoOk hall _ _ hF
      -- Resolve direct execution vs 1-step SEE retry into a single executing form (d, cs, sExec)
      have hResolved : ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields) (sExec : State),
          ExecForm real inv w sX sExec d cs ∧
          d.witness.spec.encode d.fields = w ∧
          UserReady d.form sExec ∧ CycleExecReady sExec ∧ Mem.Store.MemPremises sExec ∧
          (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = (cs.prog real d.fields).run sExec ∧
          (∀ e tE, (cs.prog real d.fields).run sExec = .error (.User e) tE → IsSEE e = false) := by
        by_cases hsee0 : ∃ e s1, (c0.prog real d0.fields).run sX = .error (.User e) s1 ∧ IsSEE e = true
        · obtain ⟨e, s1, hrun0, hisSee⟩ := hsee0
          obtain ⟨d, cs, hclAbove, hcs, hctx, hUR, hnoHalt1, hCER, hMem, hA64, hnoSee⟩ :=
            P.seeRetry real inv s c acc H sF sX drawn w d0 hexec hclass0 c0 hc0 hctx0 e s1 hrun0 hisSee
          have hfirst : (__DecodeA64 (real := real) (BitVec.toNat sX.regs._PC) w : SailM Unit) sX =
              .error (.User e) s1 := by
            rw [s7_classify_decode_agrees inv w d0 hclass0 c0 hc0 real (BitVec.toNat sX.regs._PC) sX hUR0 hctx0]
            exact hrun0
          exact ⟨d, cs, s1,
            ⟨hcs, hctx, Or.inr ⟨d0, c0, e, hclass0, hc0, hctx0, hrun0, hisSee, hclAbove, hUR.seeGe⟩⟩,
            classifyAbove_sound inv (Register.SEE.get s1.regs) w d hclAbove, hUR, hCER, hMem,
            (decodeExecute_retry_eq real w sX s1 e hnoHalt0 hfirst hisSee hnoHalt1).trans hA64, hnoSee⟩
        · have hnoSee0 : ∀ e tE, (c0.prog real d0.fields).run sX = .error (.User e) tE → IsSEE e = false := by
            intro e tE hr
            cases hs : IsSEE e with
            | false => rfl
            | true => exact absurd ⟨e, tE, hr, hs⟩ hsee0
          exact ⟨d0, c0, sX, ⟨hc0, hctx0, Or.inl ⟨hclass0, rfl⟩⟩,
            s7_classify_sound inv w d0 hclass0, hUR0, hCER0, hMem0, hDE0 hnoSee0, hnoSee0⟩
      obtain ⟨d, cs, sExec, hForm, henc, hUR, hCER, hMem, hDE', hnoSeeAll⟩ := hResolved
      -- the body up to the program
      have hpreProg : ∀ r, (cs.prog real d.fields).run sExec = r →
          (do
            let pc ← userFetchAddr
            let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
            userMid fetched.1 fetched.2
            (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
            (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 =
            (do (fun _ => r : SailM Unit); (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) sX := by
        intro r hr
        simp only [bind, EStateM.bind, hfa, hF]
        simp only [hmid, hDE', hr]
      rcases P.formEnd real inv w d henc hnoLdxp cs hForm.1 sExec hUR hCER hMem hForm.2.1 with
          ⟨sR, hrun, _⟩ | ⟨e, tE, hrun, hkind⟩
      · -- the program ends normally
        obtain ⟨sP, t, hpmu, hend, hpost, hel, hed⟩ :=
          P.retire.1 real inv s c acc H sF sX sExec drawn w d cs hexec hForm hnoLdxp sR hrun
        refine ⟨t, topLevel_of_body real s hoff hdraws htpi hreset (userBody_ok real hpre ?_ hend),
          CycleOutcome.instr w sF0 sX sExec sR d cs hForm hF0 ⟨sF, drawn, hexec⟩ (Or.inl hrun) hpost hel,
          fun hall => absurd hall hnotFault, hed⟩
        rw [hpreProg _ hrun]
        simp only [bind, EStateM.bind, hpmu]
      · -- the program raises
        have hnoSee := hnoSeeAll e tE hrun
        have hbody : (do
            let pc ← userFetchAddr
            let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
            userMid fetched.1 fetched.2
            (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
            (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e) tE := by
          rw [hpreProg _ hrun]
          simp only [bind, EStateM.bind]
        by_cases hu : (IsUNDEFINED e || IsUNPREDICTABLE e) = true
        · obtain ⟨t, hh, hexc, hed⟩ :=
            P.undefined real inv s c acc H sF sX sExec drawn w d cs hexec hForm e tE hrun hu hnoSee
          exact ⟨t, topLevel_of_body_taken real s hoff hdraws htpi hreset (userBody_err_err real hpre hbody hh),
            .exc .undefined (Or.inr (.undefined sF sX sExec tE drawn w d cs e hexec hForm hrun hu hh hexc)),
            fun hall => absurd hall hnotFault, hed⟩
        · have htk : e = .Error_ExceptionTaken () := taken_of_kind e hkind hnoSee hu
          subst htk
          by_cases hel0 : tE.regs.PSTATE.EL = 0#2
          · obtain ⟨t, hend, hpost, hel, hed⟩ :=
              P.retire.2 real inv s c acc H sF sX sExec drawn w d cs hexec hForm hnoLdxp tE hrun hel0
            exact ⟨t, topLevel_of_body real s hoff hdraws htpi hreset
              (userBody_err real hpre hbody (execHandler_taken drawn tE) hend),
              CycleOutcome.instr w sF0 sX sExec tE d cs hForm hF0 ⟨sF, drawn, hexec⟩ (Or.inr ⟨hrun, hel0⟩) hpost hel,
              fun hall => absurd hall hnotFault, hed⟩
          · obtain ⟨t, cls, hexc, hend, hed⟩ :=
              P.taken real inv s c acc H sF sX sExec drawn w d cs hexec hForm (hS sF sX sExec drawn w d cs hexec hForm) tE hrun
                hel0
            exact ⟨t, topLevel_of_body real s hoff hdraws htpi hreset
              (userBody_err real hpre hbody (execHandler_taken drawn tE) hend.1),
              .exc cls (Or.inr (.taken cls sF sX sExec tE drawn w d cs hexec hForm hrun hexc hend)),
              fun hall => absurd hall hnotFault, hed⟩
    · -- the fetch takes an exception
      have hbody : (do
          let pc ← userFetchAddr
          let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
          userMid fetched.1 fetched.2
          (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
          (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User (.Error_ExceptionTaken ())) tE := by
        simp only [bind, EStateM.bind, hfa, hF]
      have hex : CycleExc real inv s t cls := Or.inr (.fetch cls s4 tE drawn hreach hF hexc hend)
      refine ⟨t, topLevel_of_body real s hoff hdraws htpi hreset
          (userBody_err real hpre hbody (execHandler_taken drawn tE) hend.1), .exc cls hex,
        fun hall => ⟨cls, hex, ?_⟩, hed⟩
      rcases hcls with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd hall h


end

end IsaWitness.Std.Cycle.Proof
