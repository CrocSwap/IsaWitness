/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartStmts
import all IsaWitness.Std.Cycle.Proof.S3PartStmts
public import IsaWitness.Std.Cycle.Proof.S3HypDefs
import all IsaWitness.Std.Cycle.Proof.S3HypDefs
public import IsaWitness.Std.Cycle.Proof.S3Words
import all IsaWitness.Std.Cycle.Proof.S3Words
public import IsaWitness.Std.Cycle.Proof.S3Slice
public import IsaWitness.Std.Cycle.Proof.S7Complete
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
public import IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Cycle.Outcome

/-!
# S3 (classified variant): the decomposition into named parts — STATEMENTS ONLY (draft for sign-off)

The cycle as the model runs it (proved: `cycleSplit`, `userStep`, `decodeExecuteA64`):

  `__TopLevel` = draws; catch[ TakePendingInterrupts; (not taken) RESET check; `__InstructionExecute` ] topHandler
  `__InstructionExecute` = userPrefix; catch[ userFetchAddr; `__FetchInstr`; userMid; `__DecodeExecute`;
                            PMU RETIRED ] execHandler; userEnd

Real-run states: `s` →draws→ `s0` →TPI(false)→ `s1` →RESET check→ `s2` →userPrefix→ `s3` →userFetchAddr→ `s4`
→fetch→ `sF` →userMid→ `sX` →program→ `sR` →PMU RETIRED→ `sP` →userEnd→ `t`.

Every part below is stated against the real-run segment equations from the cycle-start state `s` (no invented
intermediate relations), so each is independently provable and the implication only chains them.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## Shared vocabulary -/

/-! ## The parts -/

/-! ## Bundle and target -/

/-! ## The implication -/

private theorem classify_of_word (inv : InventoryWitnesses) (w : BitVec 32) (hcl : classifyForm w ≠ none)
    (hwit : ∀ f, classifyForm w = some f → (inv f).isSome) : ∃ d, classify inv w = some d := by
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hcl
  have hm : matchesForm f w = true := by
    unfold classifyForm at hf
    have h := List.find?_some hf
    simpa using h
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp (hwit f hf)
  have hm' : w &&& f.mask = f.value ∧ ∀ c ∈ f.reserved, w &&& c.1 ≠ c.2 := by
    unfold matchesForm at hm
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq] at hm
    exact ⟨hm.1, hm.2⟩
  unfold classify
  simp only [hf]
  split
  next hinv => rw [hinv] at hW; cases hW
  next => exact ⟨_, dite_eq_left_of_eq_true (eq_true hm')⟩

private theorem execHandler_taken (drawn : __InstrEnc × BitVec 32) (tE : State) :
    execHandler drawn.1 drawn.2 (.Error_ExceptionTaken ()) tE = .ok () tE := by
  unfold execHandler
  simp [IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken]
  rfl

private theorem topLevel_eq (real : Type) [SailReal real] (s : State) (hoff : Debug.Off s) :
    (__TopLevel (real := real) () : SailM Unit) s =
      (do let req ← cycleDraws; interruptCatch req (do resetCheck; (userBody (real := real) : SailM Unit))) s := by
  rw [topLevel_userBody cycleSplit userStep s hoff]
  refine congrFun (congrArg (bind cycleDraws) (funext fun req => ?_)) s
  unfold interruptCatch
  refine congrArg (fun m => sailTryCatch m topHandler) ?_
  refine congrArg (bind (TakePendingInterrupts req)) (funext fun taken => ?_)
  split
  · unfold resetCheck
    simp only [bind_assoc]
    refine congrArg (bind (readReg Register.Branchtypetaken)) (funext fun w => ?_)
    split <;> simp
  · rfl

/-- The not-taken path: a normally ending user body ends the whole cycle normally. -/
private theorem topLevel_of_body (real : Type) [SailReal real] (s : State) (hoff : Debug.Off s)
    {req : InterruptReq} {s0 s1 s2 t : State} (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1) (hreset : resetCheck s1 = .ok () s2)
    (hb : (userBody (real := real) : SailM Unit) s2 = .ok () t) :
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
  rw [topLevel_eq real s hoff]
  simp only [bind, EStateM.bind, hdraws, interruptCatch, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, htpi,
    Bool.not_false, ↓reduceIte, hreset, hb]

private theorem userBody_err (real : Type) [SailReal real] {s2 s3 tE tH t : State}
    {drawn : __InstrEnc × BitVec 32} {e : exception} (hpre : userPrefix s2 = .ok drawn s3)
    (hbody : (do
        let pc ← userFetchAddr
        let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
        userMid fetched.1 fetched.2
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
        (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e) tE)
    (hh : execHandler drawn.1 drawn.2 e tE = .ok () tH) (hend : userEnd tH = .ok () t) :
    (userBody (real := real) : SailM Unit) s2 = .ok () t := by
  unfold userBody
  simp only [bind, EStateM.bind, hpre, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch] at hbody ⊢
  rw [hbody]
  have hres : EStateM.Backtrackable.restore tE (EStateM.Backtrackable.save s3) = tE := rfl
  simp only [hres, hh, hend]

/-- The undefined path: the handler's `ExceptionTaken` leaves the user body, skipping `userEnd`. -/
private theorem userBody_err_err (real : Type) [SailReal real] {s2 s3 tE t : State}
    {drawn : __InstrEnc × BitVec 32} {e : exception} (hpre : userPrefix s2 = .ok drawn s3)
    (hbody : (do
        let pc ← userFetchAddr
        let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
        userMid fetched.1 fetched.2
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
        (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .error (.User e) tE)
    (hh : execHandler drawn.1 drawn.2 e tE = .error (.User (.Error_ExceptionTaken ())) t) :
    (userBody (real := real) : SailM Unit) s2 = .error (.User (.Error_ExceptionTaken ())) t := by
  unfold userBody
  simp only [bind, EStateM.bind, hpre, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch] at hbody ⊢
  rw [hbody]
  have hres : EStateM.Backtrackable.restore tE (EStateM.Backtrackable.save s3) = tE := rfl
  simp only [hres, hh]

/-- An `ExceptionTaken` escaping the user body is a normal end of the cycle (`topHandler`). -/
private theorem topLevel_of_body_taken (real : Type) [SailReal real] (s : State) (hoff : Debug.Off s)
    {req : InterruptReq} {s0 s1 s2 t : State} (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1) (hreset : resetCheck s1 = .ok () s2)
    (hb : (userBody (real := real) : SailM Unit) s2 = .error (.User (.Error_ExceptionTaken ())) t) :
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
  rw [topLevel_eq real s hoff]
  simp only [bind, EStateM.bind, hdraws, interruptCatch, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, htpi,
    Bool.not_false, ↓reduceIte, hreset, hb]
  rfl

private theorem userBody_ok (real : Type) [SailReal real] {s2 s3 sP t : State}
    {drawn : __InstrEnc × BitVec 32} (hpre : userPrefix s2 = .ok drawn s3)
    (hbody : (do
        let pc ← userFetchAddr
        let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
        userMid fetched.1 fetched.2
        (__DecodeExecute (real := real) fetched.1 fetched.2 : SailM Unit)
        (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit)) s3 = .ok () sP)
    (hend : userEnd sP = .ok () t) :
    (userBody (real := real) : SailM Unit) s2 = .ok () t := by
  unfold userBody
  simp only [bind, EStateM.bind, hpre, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch] at hbody ⊢
  rw [hbody]
  simp only [hend]

theorem decodeExecute_retry_eq (real : Type) [SailReal real] (w : BitVec 32)
    (sX s1 : State) (e : exception)
    (hnoHalt0 : Halted () sX = .ok false sX)
    (hfirst : (__DecodeA64 (real := real) (BitVec.toNat sX.regs._PC) w : SailM Unit) sX = .error (.User e) s1)
    (hsee : IsSEE e = true)
    (hnoHalt1 : Halted () s1 = .ok false s1) :
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 := by
  unfold __DecodeExecute
  simp only [bind, EStateM.bind, hnoHalt0, Bool.false_eq_true, ↓reduceIte,
    __TryDecodeExecute, ExecuteA64, PreSail.sailTryCatch, sailTryCatch,
    EStateM.tryCatch, PreSail.readReg_apply, Register._PC, hfirst]
  have hres : EStateM.Backtrackable.restore s1 (EStateM.Backtrackable.save sX) = s1 := rfl
  simp only [hres, hsee, ↓reduceIte, EStateM.bind, hnoHalt1, Bool.false_eq_true, PreSail.readReg_apply]

private theorem taken_of_kind (e : exception)
    (hk : (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true)
    (hs : IsSEE e = false) (hu : ¬ (IsUNDEFINED e || IsUNPREDICTABLE e) = true) :
    e = .Error_ExceptionTaken () := by
  cases e <;> simp_all [IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken]

/-- **S3 (classified) from its parts.** -/
theorem s3Classified_of_parts (P : S3Parts) : S3ClassifiedA := by
  intro real _ _ inv s c acc H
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
              P.taken real inv s c acc H sF sX sExec drawn w d cs hexec hForm tE hrun hel0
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
