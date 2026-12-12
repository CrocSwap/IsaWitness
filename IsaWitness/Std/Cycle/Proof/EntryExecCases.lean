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
public import IsaWitness.Std.Cycle.Proof.S3ClassifiedFullV2
public import IsaWitness.Std.Cycle.Proof.EntryBeforeExec
public import IsaWitness.Std.Cycle.Proof.UndefinedProjection
public import IsaWitness.Std.Release.Premises.ApiV2357S
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

public section

/-- Only actual errors at an executing form remain here. The undefined handler
has already been accounted for, including the low vector lanes. -/
@[expose] def FormEntry (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) : Prop :=
  ∃ sF sX drawn w sExec u, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s sF sX drawn w ∧ ExecForm real inv w sX sExec d cs ∧
    ((∃ e, (cs.prog real d.fields).run sExec = .error (.User e) u ∧
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true ∧ ExecW sX u ∧
      execHandler drawn.1 drawn.2 e u = .error (.User (.Error_ExceptionTaken ())) t ∧
      projRegs t = projRegs u) ∨
    ((cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) u ∧
      u.regs.PSTATE.EL ≠ 0#2 ∧ SyncEnd u t))

/-- Retain the entry path of the very same top-level run, including retry tails. -/
theorem entry_exec_cases (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s v : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : Release.L1CycleStartPremises357S inv s c acc) (hCfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () v) (hel : v.regs.PSTATE.EL ≠ 0#2) :
    (Release.Boundary.cycleSvcWord s = none ∧ projRegs v = projRegs s) ∨
      NoTargetRetryV2 real inv s v ∨ FormEntry real inv s v := by
  have H := start.toS3Hyp
  have hS := start.runScope357S real
  rcases entry_before_exec real H hc with h | ⟨f, x, drawn, word, s4, hreach, hf, hx⟩
  · exact .inl h
  right
  have hoff := H.ready.cfg.debugOff
  obtain ⟨req, s0, s1, s2, s3, hdraws, htpi, hreset, hpre, hfa⟩ := hreach
  have hreach : ReachFetch s s4 drawn := ⟨req, s0, s1, s2, s3, hdraws, htpi, hreset, hpre, hfa⟩
  suffices hex : ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      (t.regs.PSTATE.EL = 0#2 ∨ NoTargetRetryV2 real inv s t ∨ FormEntry real inv s t) by
    obtain ⟨t, ht, he⟩ := hex
    cases hc.symm.trans ht
    exact he.resolve_left hel
  ·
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
            refine hbad ⟨t, ?_, .inr (.inl ⟨sF,sX,drawn,w,d0,c0,e,s1,e',tE,hexec,hclass0,hc0,hctx0,hrun0,
              hisSee,hn,halt1,tail,hd,he,hr⟩)⟩
            rcases hh with hh | ⟨rfl, hend⟩
            · exact topLevel_of_body_taken real s hoff hdraws htpi hreset (userBody_err_err real hpre hbody hh)
            · exact topLevel_of_body real s hoff hdraws htpi hreset
                (userBody_err real hpre hbody (execHandler_taken drawn tE) hend)
          rcases SeeRetryV2F.s3_partSeeRetryV2_proved real inv s c acc H wr sF sX drawn w d0 hexec hclass0 c0 hc0 hctx0 e s1 hrun0 hisSee with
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
      have ho := formRun_scoped_closed real inv s c acc H hCfg sF sX sExec drawn w d cs hexec hForm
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
          .inl hel⟩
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
          obtain ⟨t, hh, _, eq⟩ := undefined_projection hW drawn.1 drawn.2 e hu
          exact ⟨t, topLevel_of_body_taken real s hoff hdraws htpi hreset (userBody_err_err real hpre hbody hh),
            .inr (.inr ⟨sF, sX, drawn, w, sExec, tE, d, cs, hexec, hForm,
              .inl ⟨e, hrun, hu, hW, hh, eq⟩⟩)⟩
        · have htk : e = .Error_ExceptionTaken () := taken_of_kind e hkind hnoSee hu
          subst htk
          by_cases hel0 : tE.regs.PSTATE.EL = 0#2
          · simp only [IsExceptionTaken, ite_true] at hW
            obtain ⟨t,hend,hpost,hel,hed⟩ := (earlyEndDone_iff tE).1 (earlyEndDone_of_execW (hW hel0)).2
            exact ⟨t, topLevel_of_body real s hoff hdraws htpi hreset
              (userBody_err real hpre hbody (execHandler_taken drawn tE) hend),
              .inl hel⟩
          · obtain ⟨t, cls, hexc, hend, hed⟩ :=
              s3_partTaken_bound_finalV2 real inv s c acc H hCfg sF sX sExec drawn w d cs hexec hForm (hS sF sX sExec drawn w d cs hexec hForm) tE hrun
                hel0
            exact ⟨t, topLevel_of_body real s hoff hdraws htpi hreset
              (userBody_err real hpre hbody (execHandler_taken drawn tE) hend.1),
              .inr (.inr ⟨sF, sX, drawn, w, sExec, tE, d, cs, hexec, hForm, .inr ⟨hrun, hel0, hend⟩⟩)⟩
    · rw [hf] at hF; cases hF

end
end IsaWitness.Std.Cycle.Proof

