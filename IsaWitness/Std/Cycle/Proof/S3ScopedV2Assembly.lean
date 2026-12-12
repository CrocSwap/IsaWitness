/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Cycle.Proof.S3RetryRunV2
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
public import IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3RetryRunV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
public import IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
public import IsaWitness.Std.Cycle.Proof.S3PartInterrupt
public import IsaWitness.Std.Cycle.Proof.S3PartPrefixFetch
public import IsaWitness.Std.Cycle.Proof.S3PartMidRetire
public import IsaWitness.Std.Cycle.Proof.S3UndefinedV2
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryV2
import all IsaWitness.Std.Cycle.Proof.S3PartSeeRetryV2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/-- Assemble the versioned whole-cycle result from the scoped form run and taken result.
A retry without a target finishes through its decoder tail instead of an executing form. -/
theorem s3ClassifiedScopedV2_of_parts {S : ∀ {α : Type}, State → Call α → Prop}
    (runAll : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc → CfgScope s →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
      (cs.prog real d.fields).CallArgs S (fun _ => True) →
    RunOK (ExecW sX) (fun t => t.regs.PSTATE.EL = 0#2 → ExecW sX t) ((cs.prog real d.fields).run sExec))
    (taken : PartTakenScopedByCfg S) (retry : PartSeeRetryV2) :
    S3ClassifiedScopedV2 S := by
  intro real _ _ inv s c acc H hCfg wr hS
  unfold S3ConclusionV2
  have hoff : Debug.Off s := H.ready.cfg.debugOff
  let AllFault : Prop := ∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
    s.regs._PC).alts, alt.outcome = .fault k lvl
  suffices hmain : ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ CycleOutcomeV2 real inv s t ∧
      (AllFault → ∃ cls, CycleExc real inv s t cls ∧
        (cls = .instrAbort ∨ cls = .alignment ∨ cls = .irq ∨ cls = .fiq ∨ cls = .serror)) ∧ EdscrOk t by
    obtain ⟨t, hrun, rest⟩ := hmain
    exact ⟨fun err t' h => (by rw [hrun] at h; cases h), t, hrun, rest⟩
  obtain ⟨req, s0, hdraws, hint⟩ := s3_partInterrupt inv s c acc H
  rcases hint with htaken | ⟨s1, htpi⟩
  · -- a pending interrupt is taken
    obtain ⟨t, hcatch, cls, hcls, hout, hed⟩ := htaken (do resetCheck; (userBody (real := real) : SailM Unit))
    have hex : CycleExc real inv s t cls := Or.inl ⟨hcls, hout⟩
    refine ⟨t, ?_, .inl (.exc cls hex), fun _ => ⟨cls, hex, ?_⟩, hed⟩
    · rw [topLevel_eq real s hoff]
      simp only [bind, EStateM.bind, hdraws]
      exact hcatch
    · rcases hcls with h | h | h <;> simp [h]
  · -- no interrupt: the user body
    obtain ⟨s2, drawn, s3, s4, hreset, hpre, hfa⟩ := s3_partPrefix inv s c acc H req s0 s1 hdraws htpi
    have hreach : ReachFetch s s4 drawn := ⟨req, s0, s1, s2, s3, hdraws, htpi, hreset, hpre, hfa⟩
    obtain ⟨hfetch, hnoOk⟩ := s3_partFetch inv s c acc H s4 drawn hreach
    rcases hfetch with ⟨alt, halt, pa, a, g, p, sF, sF0, hout, hF, hF0⟩ | ⟨tE, t, cls, hF, hexc, hend, hed, hcls⟩
    · -- the fetch returns a word
      obtain ⟨w, hw⟩ : ∃ w, w = altWord s c alt pa := ⟨_, rfl⟩
      rw [← hw] at hF hF0
      obtain ⟨d0, hclass0⟩ := classify_of_word inv w (hw ▸ H.classified alt halt pa a g p hout)
        (hw ▸ H.witnessed alt halt pa a g p hout)
      obtain ⟨sX, hmid⟩ := s3_partMid inv s c acc H s4 drawn w sF hreach hF
      have hexec : ReachExec s sF sX drawn w := ⟨s4, hreach, hF, hmid⟩
      obtain ⟨hUR0, hnoHalt0, hCER0, hMem0⟩ := s3_partReadyExec inv s c acc H sF sX drawn w d0 hexec hclass0
      obtain ⟨c0, hc0, hctx0, hDE0⟩ := s3_decodeExecute_of_classify real inv w d0 hclass0 sX hUR0 hnoHalt0
      have hnoLdxp : LdxpOverlap128Word w = false := hw ▸ H.noLdxpDefect alt halt pa a g p hout
      have hnotFault : ¬ AllFault := fun hall => hnoOk hall _ _ hF
      -- Resolve direct execution vs 1-step SEE retry into a single executing form (d, cs, sExec)
      apply Classical.byContradiction
      intro hbad
      apply hbad
      have hResolved : ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields) (sExec : State),
          ExecForm real inv w sX sExec d cs ∧
          d.witness.spec.encode d.fields = w ∧
          UserReady d.form sExec ∧ CycleExecReady sExec ∧ Mem.Store.MemPremises sExec ∧
          (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = (cs.prog real d.fields).run sExec ∧
          (∀ e tE, (cs.prog real d.fields).run sExec = .error (.User e) tE → IsSEE e = false) := by
        by_cases hsee0 : ∃ e s1, (c0.prog real d0.fields).run sX = .error (.User e) s1 ∧ IsSEE e = true
        · obtain ⟨e, s1, hrun0, hisSee⟩ := hsee0
          have hfirst : (__DecodeA64 (real := real) (BitVec.toNat sX.regs._PC) w : SailM Unit) sX =
              .error (.User e) s1 := by
            rw [s7_classify_decode_agrees inv w d0 hclass0 c0 hc0 real (BitVec.toNat sX.regs._PC) sX hUR0 hctx0]
            exact hrun0
          have closeTail (hn : classifyAbove inv (Register.SEE.get s1.regs) w = none)
              (halt1 : Halted () s1 = .ok false s1) (tail : RetryTailV2 real w s1) : False := by
            obtain ⟨hExec, _, ha64, _⟩ := reachExec_execInv H hexec
            have hI := S3SeeRetryFinal.seeRetryInv_of_link H.invCanon
              (S3PartTakenCensusV2.drawsSafe_s3_free inv s c acc H) hclass0 hc0 hctx0 hrun0 hisSee hExec
            obtain ⟨e', tE, t, hd, hr, hed, hh⟩ := retryRun real drawn ha64 hI tail
            have he := (decodeExecute_retry_eq real w sX s1 e hnoHalt0 hfirst hisSee halt1).trans hd
            have hbody : (do
                let pc ← userFetchAddr
                let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
                userMid fetched.1 fetched.2
                (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
                (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e') tE := by
              simp only [bind, EStateM.bind, hfa, hF, hmid, he]
            refine hbad ⟨t, ?_, .inr ⟨sF,sX,drawn,w,d0,c0,e,s1,e',tE,hexec,hclass0,hc0,hctx0,hrun0,
              hisSee,hn,halt1,tail,hd,he,hr⟩, fun hall => absurd hall hnotFault, hed⟩
            rcases hh with hh | ⟨rfl, hend⟩
            · exact topLevel_of_body_taken real s hoff hdraws htpi hreset (userBody_err_err real hpre hbody hh)
            · exact topLevel_of_body real s hoff hdraws htpi hreset
                (userBody_err real hpre hbody (execHandler_taken drawn tE) hend)
          rcases retry real inv s c acc H wr sF sX drawn w d0 hexec hclass0 c0 hc0 hctx0 e s1 hrun0 hisSee with
            ⟨d, cs, hclAbove, hcs, hctx, hUR, hnoHalt1, hCER, hMem, hA64, hnoSee⟩ | hB | hC
          case inr.inl => exact (closeTail hB.1 hB.2.1 (.inl hB.2.2.2.2)).elim
          case inr.inr => exact (closeTail hC.2.1 hC.2.2.1 (.inr ⟨hC.1, hC.2.2.2.2.2⟩)).elim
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
      have ho := runAll real inv s c acc H hCfg sF sX sExec drawn w d cs hexec hForm
        (hS sF sX sExec drawn w d cs hexec hForm)
      have aux : (∃ t, (cs.prog real d.fields).run sExec = .ok () t ∧ ExecW sX t) ∨
          (∃ e t, (cs.prog real d.fields).run sExec = .error (.User e) t ∧ AllowedExc e ∧
            (if IsExceptionTaken e then (t.regs.PSTATE.EL = 0#2 → ExecW sX t) else ExecW sX t)) := by
        revert ho
        rcases (cs.prog real d.fields).run sExec with ⟨_, t⟩ | ⟨e,t⟩
        · exact fun h => Or.inl ⟨t,rfl,h⟩
        · cases e with
          | User e => exact fun h => Or.inr ⟨e,t,rfl,h⟩
          | _ => exact fun h => h.elim
      rcases aux with ⟨sR, hrun, hW⟩ | ⟨e, tE, hrun, hkind, hW⟩
      · obtain ⟨step, ns⟩ := (cycleExecReady_iff sR).1 hW.1
        obtain ⟨sP,t,hpmu,hend,hpost,hel,hed⟩ := retire_of_ready sR step ns step.user.el0 (thisInstrA64_iff.1 hW.2.1.2) hW.2.2.2.1
        refine ⟨t, topLevel_of_body real s hoff hdraws htpi hreset (userBody_ok real hpre ?_ hend),
          .inl (CycleOutcome.instr w sF0 sX sExec sR d cs hForm hF0 ⟨sF, drawn, hexec⟩ (Or.inl hrun) hpost hel),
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
        · have nt : IsExceptionTaken e = false := by cases e <;> first | rfl | contradiction
          simp only [nt, Bool.false_eq_true, ite_false] at hW
          obtain ⟨t,hh,hexc,hed,_⟩ := undefined_entryV2 tE hW.1 hW.2.1.1 hW.2.2.1 drawn.1 drawn.2 e hu
          exact ⟨t, topLevel_of_body_taken real s hoff hdraws htpi hreset (userBody_err_err real hpre hbody hh),
            .inl (.exc .undefined (Or.inr (.undefined sF sX sExec tE drawn w d cs e hexec hForm hrun hu hh hexc))),
            fun hall => absurd hall hnotFault, hed⟩
        · have htk : e = .Error_ExceptionTaken () := taken_of_kind e hkind hnoSee hu
          subst htk
          by_cases hel0 : tE.regs.PSTATE.EL = 0#2
          · simp only [IsExceptionTaken, ite_true] at hW
            obtain ⟨t,hend,hpost,hel,hed⟩ := (earlyEndDone_iff tE).1 (earlyEndDone_of_execW (hW hel0)).2
            exact ⟨t, topLevel_of_body real s hoff hdraws htpi hreset
              (userBody_err real hpre hbody (execHandler_taken drawn tE) hend),
              .inl (CycleOutcome.instr w sF0 sX sExec tE d cs hForm hF0 ⟨sF, drawn, hexec⟩ (Or.inr ⟨hrun, hel0⟩) hpost hel),
              fun hall => absurd hall hnotFault, hed⟩
          · obtain ⟨t, cls, hexc, hend, hed⟩ :=
              taken real inv s c acc H hCfg sF sX sExec drawn w d cs hexec hForm (hS sF sX sExec drawn w d cs hexec hForm) tE hrun
                hel0
            exact ⟨t, topLevel_of_body real s hoff hdraws htpi hreset
              (userBody_err real hpre hbody (execHandler_taken drawn tE) hend.1),
              .inl (.exc cls (Or.inr (.taken cls sF sX sExec tE drawn w d cs hexec hForm hrun hexc hend))),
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
          (userBody_err real hpre hbody (execHandler_taken drawn tE) hend.1), .inl (.exc cls hex),
        fun hall => ⟨cls, hex, ?_⟩, hed⟩
      rcases hcls with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd hall h


end

end IsaWitness.Std.Cycle.Proof
