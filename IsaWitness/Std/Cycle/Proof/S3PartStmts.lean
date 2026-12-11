/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3HypDefs
public import IsaWitness.Std.Cycle.OutcomeDefs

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

/-- The final EDSCR status conjunct of S3. -/
def EdscrOk (t : State) : Prop :=
  (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))

/-- A cycle that ends in an interrupt entry of a class allowed by `P`, measured from the cycle start `s`. -/
def ExcEnd (P : ExceptionClass → Prop) (s t : State) : Prop :=
  ∃ cls, P cls ∧ InterruptOutcome cls s t ∧ EdscrOk t

/-- `__TopLevel`'s catch block (from `CycleSplit`) with the not-taken continuation abstracted. -/
noncomputable def interruptCatch (req : InterruptReq) (k : SailM Unit) : SailM Unit :=
  sailTryCatch (do
      let taken ← TakePendingInterrupts req
      if (! taken : Bool) then k else pure ())
    topHandler

/-- The word fetched through a mapped alternative. -/
noncomputable def altWord (s : State) (c : Translate.Cfg) (alt : Translate.Alt) (pa : Nat) : BitVec 32 :=
  readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa

/-! ## The parts -/

/-- **(a1) Interrupt decision.** The draws succeed; either a pending interrupt is taken (for every not-taken
continuation the catch block ends normally with an IRQ/FIQ/SError entry from `s`), or none is taken. -/
def PartInterrupt : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∃ req s0, cycleDraws s = .ok req s0 ∧
      ((∀ k : SailM Unit, ∃ t, interruptCatch req k s0 = .ok () t ∧
          ExcEnd (fun cls => cls = .irq ∨ cls = .fiq ∨ cls = .serror) s t) ∨
       ∃ s1, TakePendingInterrupts req s0 = .ok false s1)

/-- **(a2) Prefix to the fetch.** After a not-taken interrupt decision, the RESET check, `userPrefix` and
`userFetchAddr` succeed, the last returning the cycle-start PC. -/
def PartPrefix : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ req s0 s1, cycleDraws s = .ok req s0 → TakePendingInterrupts req s0 = .ok false s1 →
      ∃ s2 drawn s3 s4, resetCheck s1 = .ok () s2 ∧ userPrefix s2 = .ok drawn s3 ∧
        userFetchAddr s3 = .ok s.regs._PC s4

/-- **(a3) Fetch.** From the real pre-fetch state, the fetch either returns the word of some mapped alternative
(and so does the virtual fetch from `s` that `CycleOutcome.instr` records), or takes an exception; on a
`.fault` translation outcome it never returns a word, and the exception is an instruction abort or a PC alignment
fault. The entry is measured from the real pre-fetch state `s4` (pre-entry writes: `fetchEntryFp`); the exception
path ends the cycle (`execHandler` is `pure` on `ExceptionTaken`; then `userEnd`). -/
def PartFetch : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ s4 drawn, ReachFetch s s4 drawn →
      ((∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∃ pa a g p sF sF0, alt.outcome = .ok pa a g p ∧
          (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, altWord s c alt pa) sF ∧
          (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, altWord s c alt pa) sF0) ∨
      (∃ tE t cls,
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .error (.User (.Error_ExceptionTaken ())) tE ∧
        ExceptionOutcomeFrom fetchEntryFp cls s4 tE ∧ SyncEnd tE t ∧ EdscrOk t ∧
        (cls = .instrAbort ∨ cls = .alignment ∨
          ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
              s.regs._PC).alts, alt.outcome = .fault k lvl) → False)))) ∧
      ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
          alt.outcome = .fault k lvl) →
        ∀ r sF, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 ≠ .ok r sF)

/-- **(a4) Mid.** After a successful fetch, `userMid` succeeds. -/
def PartMid : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ s4 drawn w sF, ReachFetch s s4 drawn →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF →
      ∃ sX, userMid .__A64 w sF = .ok () sX

/-- **(e1) Readiness at decode.** At the real pre-decode state of a classified word: user-ready for the form (in
particular `SEE < seeIndex`), not halted, and cycle-execute ready. (Feeds `s3_decodeExecute_of_classify` and (c).) -/
def PartReadyExec : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ sF sX drawn w (d : DecodedForm inv), ReachExec s sF sX drawn w → classify inv w = some d →
      UserReady d.form sX ∧ Halted () sX = .ok false sX ∧ CycleExecReady sX ∧ Mem.Store.MemPremises sX

/-- **(c) Per-form end state (every witnessed form).** From an execute-ready state, the case program either ends
normally at EL0, or raises a `User` exception that is SEE, UNDEFINED/UNPREDICTABLE, or `ExceptionTaken`; it never
returns a non-`User` (model) error. -/
def PartFormEnd : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (w : BitVec 32)
    (d : DecodedForm inv), d.witness.spec.encode d.fields = w → LdxpOverlap128Word w = false →
    ∀ (c : Case d.witness.spec.Fields), c ∈ d.witness.spec.cases →
    ∀ sX : State, UserReady d.form sX → CycleExecReady sX → Mem.Store.MemPremises sX → c.ctx.Holds sX.regs →
      (∃ sR, (c.prog real d.fields).run sX = .ok () sR ∧ sR.regs.PSTATE.EL = 0#2) ∨
      (∃ e tE, (c.prog real d.fields).run sX = .error (.User e) tE ∧
        (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true)

/-- **(d-see) SEE retry resolution.** (AMENDMENT (signed by Doug 2026-12-10), replacing `PartNoSee`.)
When the classified form's program raises `Error_See` from `sX` to `s1` (the 3 shadowing families:
PAC hints, `XAFLAG`/`AXFLAG`, `asimdimm`), `__DecodeExecute` retries `ExecuteA64`: `s1` is not halted,
keeps `CycleExecReady` and `MemPremises`, and decodes to a witnessed form `d` (`encode d.fields = w`,
`UserReady d.form s1`, covering case `cs`) whose program agrees with `__DecodeA64` at `s1` and raises
no further `Error_See`. -/
def PartSeeRetry : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ sF sX drawn w (d0 : DecodedForm inv), ReachExec s sF sX drawn w → classify inv w = some d0 →
    ∀ (c0 : Case d0.witness.spec.Fields), c0 ∈ d0.witness.spec.cases → c0.ctx.Holds sX.regs →
    ∀ e s1, (c0.prog real d0.fields).run sX = .error (.User e) s1 → IsSEE e = true →
      ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
        classifyAbove inv (Register.SEE.get s1.regs) w = some d ∧
        cs ∈ d.witness.spec.cases ∧ cs.ctx.Holds s1.regs ∧
        UserReady d.form s1 ∧ Halted () s1 = .ok false s1 ∧
        CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
        (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
          (cs.prog real d.fields).run s1 ∧
        (∀ e' t', (cs.prog real d.fields).run s1 = .error (.User e') t' → IsSEE e' = false)

/-- **(d-undef) UNDEFINED / UNPREDICTABLE.** The program's UNDEFINED (or UNPREDICTABLE) exception is turned by
`execHandler` into `AArch64_UndefinedFault`, an `.undefined` entry measured from the program's error state `tE`. Its
`ExceptionTaken` leaves the instruction step (no `userEnd`) and `topHandler` ends the cycle at the entry state. -/
def PartUndefined : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    ∀ e tE, (cs.prog real d.fields).run sExec = .error (.User e) tE →
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true → IsSEE e = false →
      ∃ t, execHandler drawn.1 drawn.2 e tE = .error (.User (.Error_ExceptionTaken ())) t ∧
        ExceptionOutcomeFrom [] .undefined tE t ∧ EdscrOk t

/-- **(d-taken) In-instruction exception entry.** (AMENDMENT (signed by Doug 2026-12-10): guarded by
`tE.regs.PSTATE.EL ≠ 0#2` and EL3 synchronous targets allowed; AMENDMENT (signed by Doug 2026-12-10):
pre-entry writes include `callWrites d.witness.effects.calls`, and executing form reached via `ExecForm`.) -/
def PartTaken : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    ∀ tE, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) tE →
      tE.regs.PSTATE.EL ≠ 0#2 →
      ∃ t cls, ExceptionOutcomeTaken (takenWrites d.witness.effects.writes ++ callWrites d.witness.effects.calls ++ [.bInt .SEE]) cls sX tE ∧
        SyncEnd tE t ∧ EdscrOk t

/-- **(f) Retire and end.** (AMENDMENT (signed by Doug 2026-12-10): split into normal and early-end arms;
AMENDMENT (signed by Doug 2026-12-10): executing form reached via `ExecForm`.) -/
def PartRetire : Prop :=
  (∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    LdxpOverlap128Word w = false →
    ∀ sR, (cs.prog real d.fields).run sExec = .ok () sR →
      ∃ sP t, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sR = .ok () sP ∧ userEnd sP = .ok () t ∧
        EndOfInstructionPost sR t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t) ∧
  (∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    LdxpOverlap128Word w = false →
    ∀ sMid, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid →
      sMid.regs.PSTATE.EL = 0#2 →
      ∃ t, userEnd sMid = .ok () t ∧ EndOfInstructionPost sMid t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t)

/-! ## Bundle and target -/

/-- The named parts. -/
structure S3Parts : Prop where
  interrupt : PartInterrupt
  prefix_ : PartPrefix
  fetch : PartFetch
  mid : PartMid
  readyExec : PartReadyExec
  seeRetry : PartSeeRetry
  formEnd : PartFormEnd
  undefined : PartUndefined
  taken : PartTaken
  retire : PartRetire

/-- The target: `s3_topLevel_cycle_classified` with the combined amendments (the signed conclusion `S3Conclusion` of
`Cycle.Outcome`; the hypotheses `S3Hyp`). -/
def S3ClassifiedA : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State)
    (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc → S3Conclusion real inv s c acc

/-! ## The implication -/

end

end IsaWitness.Std.Cycle.Proof
