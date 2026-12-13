/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Vocab

@[expose] public section

/-! # Cycle.Outcome: foundational (statements only; text verbatim from the
signed-statement reference set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: IsaWitness/Std/Cycle/OutcomeDefs.lean
namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView

/-- An S6 entry outcome measured from the entry segment's start `s` to the entry state `t`, allowing
the segment's declared pre-entry writes `extra` (added to the receipt's footprint). With `extra =
[]`
it is `ExceptionOutcome`, except that the FAR conjunct is guarded by `reportsFar rec.exceptype`
(signed by Doug,
2026-12-10: an SP-alignment entry writes an UNKNOWN FAR) and the target level is widened to EL3
(AMENDMENT (signed by Doug 2026-12-10): EL3 synchronous target). -/
def ExceptionOutcomeFrom (extra : Footprint) (cls : ExceptionClass) (s t : State) : Prop :=
  ∃ (el : BitVec 2) (rec : ArmFull.ExceptionRecord) (ret : BitVec 64) (off : Int),
    (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
    cls = ExceptionClass.ofException rec.exceptype ∧
    t.regs.PSTATE.EL = el ∧
    Exception.Iesb.Receipt { Exception.Iesb.entrySub with spe := Exception.Iesb.entrySub.spe ++
        extra }
      el rec ret off s t ∧
    (IsaWitness.Std.Exception.reportsFar rec.exceptype = true → t.regs.bank_BitVec_64 (farOf el) =
        rec.vaddress)

/-- The interrupt arm's pre-entry writes: a virtual SError clears `HCR_EL2.VSE` before the entry
(signed by Doug,
2026-12-10). -/
def interruptEntryFp : Footprint := [.bBitVec_64 .HCR_EL2]

/-- An interrupt entry measured from the cycle start `s`: `ExceptionOutcomeFrom interruptEntryFp`,
with the target
level widened to EL3 (a physical IRQ or FIQ routed to EL3 by `SCR_EL3.IRQ`/`SCR_EL3.FIQ`; option
    (A), signed by Doug,
2026-12-10). -/
def InterruptOutcome (cls : ExceptionClass) (s t : State) : Prop :=
  ∃ (el : BitVec 2) (rec : ArmFull.ExceptionRecord) (ret : BitVec 64) (off : Int),
    (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
    cls = ExceptionClass.ofException rec.exceptype ∧
    t.regs.PSTATE.EL = el ∧
    Exception.Iesb.Receipt { Exception.Iesb.entrySub with spe := Exception.Iesb.entrySub.spe ++
        interruptEntryFp }
      el rec ret off s t ∧
    (IsaWitness.Std.Exception.reportsFar rec.exceptype = true → t.regs.bank_BitVec_64 (farOf el) =
        rec.vaddress)

/-- OPTION 1 (signed by Doug, 2026-12-10): the memory a program may leave changed when it takes an
exception after earlier writes
(a page-crossing STP/STR Q whose second half faults). A byte changes only inside a page that some
    successful write
translation from `s` reaches, or inside a descriptor some walk from `s` reads, and then only in its
    AF/AP[2] flag
bits (`Translate.FlagsOnly`; hardware access-flag and dirty-state updates). Allocation tags are
    unchanged. -/
def TakenMem (s t : State) : Prop :=
  t.tags = s.tags ∧
  ∀ a : Nat, t.mem.get? a ≠ s.mem.get? a →
    (∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c
        ∧
      acc.write = true ∧ ∃ alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts,
        ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧ a / 4096 = pa / 4096) ∨
    (∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c
        ∧
      ∃ d ∈ (Translate.translate c (Translate.memOf s) acc va).reads, d ≤ a ∧ a < d + 8 ∧
        Translate.FlagsOnly (Translate.readDesc (Translate.memOf s) c.ee d) (Translate.readDesc
            (Translate.memOf t) c.ee d))

/-- `Iesb.Receipt` with its memory clause (`t.mem = s.mem ∧ t.tags = s.tags`) replaced by `M s t`;
every register
clause verbatim. -/
def ReceiptMem (M : State → State → Prop) (sub : IsaWitness.Std.Exception.SubFootprints) (el :
    BitVec 2) (rec : ArmFull.ExceptionRecord)
    (ret : BitVec 64) (off : Int) (s t : State) : Prop :=
  ∃ (q : IsaWitness.Std.Exception.EntryQ) (d : IsaWitness.Std.Exception.EntryDraws),
    q.Reads el rec off s ∧
    t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.elrOf el) = ret ∧
    t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.spsrOf el) = IsaWitness.Std.Exception.entrySpsr
        q rec d ∧
    t.regs.PSTATE = { IsaWitness.Std.Exception.entryPState q el s.regs.PSTATE with
      N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z, C := s.regs.PSTATE.C, V := s.regs.PSTATE.V } ∧
    t.regs._PC = q.pc ∧
    (IsaWitness.Std.Exception.reports rec = true → t.regs.bank_BitVec_64
        (IsaWitness.Std.Exception.esrOf el) = IsaWitness.Std.Exception.esrValue q rec) ∧
    (IsaWitness.Std.Exception.entryFootprint el (sub.sve ++ sub.brbe ++ sub.spe)).restore s.regs
        t.regs = s.regs ∧
    M s t

/-- `ExceptionOutcomeFrom` with the receipt's memory clause relaxed to `TakenMem` (option 1, signed
by Doug 2026-12-10;
AMENDMENT (signed by Doug 2026-12-10): EL3 synchronous target allowed). -/
def ExceptionOutcomeTaken (extra : Footprint) (cls : ExceptionClass) (s t : State) : Prop :=
  ∃ (el : BitVec 2) (rec : ArmFull.ExceptionRecord) (ret : BitVec 64) (off : Int),
    (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
    cls = ExceptionClass.ofException rec.exceptype ∧
    t.regs.PSTATE.EL = el ∧
    ReceiptMem TakenMem { Exception.Iesb.entrySub with spe := Exception.Iesb.entrySub.spe ++ extra }
      el rec ret off s t ∧
    (IsaWitness.Std.Exception.reportsFar rec.exceptype = true → t.regs.bank_BitVec_64 (farOf el) =
        rec.vaddress)

/-- The fetch's pre-entry writes (those of `fetchRegs`). -/
def fetchEntryFp : Footprint :=
  [.bBool .InGuardedPage, .bBool .«__InstructionStep», .field .BTypeCompatible]

/-- After a synchronous entry, the cycle end `userEnd` runs: its post-state, FAR registers kept. -/
def SyncEnd (tE t : State) : Prop :=
  userEnd tE = .ok () t ∧ EndOfInstructionPost tE t ∧
  t.regs.bank_BitVec_64 .FAR_EL1 = tE.regs.bank_BitVec_64 .FAR_EL1 ∧
  t.regs.bank_BitVec_64 .FAR_EL2 = tE.regs.bank_BitVec_64 .FAR_EL2

/-- The literal RESET check of `__TopLevel` (from `CycleSplit`). -/
noncomputable def resetCheck : ArmFull.SailM Unit := do
  let w ← (( do ArmFull.readReg ArmFull.Register.Branchtypetaken ) : ArmFull.SailM
      ArmFull.BranchType )
  if ((BEq.beq w ArmFull.BranchType.BranchType_RESET) : Bool)
  then
    (do
      (ArmFull.Functions.CheckResetCatch ())
      ArmFull.writeReg ArmFull.Register.Branchtypetaken ArmFull.BranchType.BranchType_UNKNOWN)
  else (pure (()))

/-- The real run from the cycle start `s` up to the fetch: not-taken interrupt decision, RESET
check,
`userPrefix` (drawn encoding/word `drawn`), `userFetchAddr` (returning the cycle-start PC), ending
    at `s4`. -/
def ReachFetch (s s4 : State) (drawn : ArmFull.__InstrEnc × BitVec 32) : Prop :=
  ∃ req s0 s1 s2 s3,
    cycleDraws s = .ok req s0 ∧ ArmFull.Functions.TakePendingInterrupts req s0 = .ok false s1 ∧
    resetCheck s1 = .ok () s2 ∧ userPrefix s2 = .ok drawn s3 ∧ userFetchAddr s3 = .ok s.regs._PC s4

/-- The real run from `s` up to `__DecodeExecute`: `ReachFetch`, a successful A64 fetch of `w` at
`sF`,
`userMid` ending at `sX` (the real pre-decode state). -/
def ReachExec (s sF sX : State) (drawn : ArmFull.__InstrEnc × BitVec 32) (w : BitVec 32) : Prop :=
  ∃ s4, ReachFetch s s4 drawn ∧
    (ArmFull.Functions.__FetchInstr s.regs._PC : ArmFull.SailM (ArmFull.__InstrEnc × BitVec 32)) s4
        = .ok (.__A64, w) sF ∧
    userMid .__A64 w sF = .ok () sX

/-- AMENDMENT (signed by Doug 2026-12-10): first form in `allForms` matching `w` with `see <
f.seeIndex`
(the re-decode target selected by `__DecodeExecute` after `Error_See` raises `SEE` to `see`). -/
def classifyFormAbove (see : Int) (w : BitVec 32) : Option Form :=
  allForms.find? (fun f => decide (see < f.seeIndex) && matchesForm f w)

/-- AMENDMENT (signed by Doug 2026-12-10): decoded form for `w` above `SEE = see`, pinning the
SEE-retry
target uniquely to the model's re-decode (ruling out the shadowing form `d0`, which raised `SEE` to
`d0.form.seeIndex`). -/
noncomputable def classifyAbove (inv : InventoryWitnesses) (see : Int) (w : BitVec 32) :
    Option (DecodedForm inv) :=
  match classifyFormAbove see w with
  | none => none
  | some f =>
      match hinv : inv f with
      | none => none
      | some W =>
          if hm : w &&& f.mask = f.value ∧ ∀ c ∈ f.reserved, w &&& c.1 ≠ c.2 then
            some ⟨f, W, hinv, Classical.choose (W.spec.encode_onto w hm.1 hm.2)⟩
          else none

/-- AMENDMENT (signed by Doug 2026-12-10): the executing form `d`,
covering case `c`, and execution start state `sExec` reached by `__DecodeExecute` on `w` from `sX`.
Either `classify inv w = some d` runs directly at `sExec = sX`, or `classify inv w = some d0` raises
`Error_See` to `sExec` and `__DecodeExecute` re-decodes above `sExec`'s `SEE` to the unique target
`classifyAbove inv (Register.SEE.get sExec.regs) w = some d` with `d`'s `seeFloor` met. -/
def ExecForm (real : Type) [Sail.SailReal real] (inv : InventoryWitnesses) (w : BitVec 32)
    (sX sExec : State) (d : DecodedForm inv) (c : Case d.witness.spec.Fields) : Prop :=
  c ∈ d.witness.spec.cases ∧ c.ctx.Holds sExec.regs ∧
  ((classify inv w = some d ∧ sExec = sX) ∨
   (∃ (d0 : DecodedForm inv) (c0 : Case d0.witness.spec.Fields) (e : ArmFull.exception),
     classify inv w = some d0 ∧ c0 ∈ d0.witness.spec.cases ∧ c0.ctx.Holds sX.regs ∧
     (c0.prog real d0.fields).run sX = .error (.User e) sExec ∧ ArmFull.Functions.IsSEE e = true ∧
     classifyAbove inv (ArmFull.Register.SEE.get sExec.regs) w = some d ∧
     (∀ fl, d.form.seeFloor = some fl → fl ≤ ArmFull.Register.SEE.get sExec.regs)))

/-- A synchronous entry of THIS run: segment start, entry state and pre-entry writes are pinned by
the run's own chain from `s`. -/
inductive SyncEntry (real : Type) [Sail.SailReal real] (inv : InventoryWitnesses) (s t : State) :
    ExceptionClass → Prop where
  /-- Fetch abort / PC alignment / illegal state: entry inside `__FetchInstr`, from the real
  pre-fetch state. -/
  | fetch (cls : ExceptionClass) (s4 tE : State) (drawn : ArmFull.__InstrEnc × BitVec 32)
      (hreach : ReachFetch s s4 drawn)
      (hseg : (ArmFull.Functions.__FetchInstr s.regs._PC : ArmFull.SailM (ArmFull.__InstrEnc ×
          BitVec 32)) s4 =
        .error (.User (.Error_ExceptionTaken ())) tE)
      (hout : ExceptionOutcomeFrom fetchEntryFp cls s4 tE)
      (hend : SyncEnd tE t) : SyncEntry real inv s t cls
  /-- The program takes an exception (through its calls), from the real pre-decode state (or after a
  SEE retry).
  AMENDMENT (signed by Doug 2026-12-10): pre-entry writes include `callWrites
      d.witness.effects.calls`. -/
  | taken (cls : ExceptionClass) (sF sX sExec tE : State) (drawn : ArmFull.__InstrEnc × BitVec 32)
      (w : BitVec 32)
      (d : DecodedForm inv) (c : Case d.witness.spec.Fields)
      (hexec : ReachExec s sF sX drawn w)
      (hform : ExecForm real inv w sX sExec d c)
      (hrun : (c.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) tE)
      (hout : ExceptionOutcomeTaken (takenWrites d.witness.effects.writes ++ callWrites
          d.witness.effects.calls ++ [.bInt .SEE]) cls sX tE)
      (hend : SyncEnd tE t) : SyncEntry real inv s t cls
  /-- UNDEFINED / UNPREDICTABLE: `execHandler`'s `AArch64_UndefinedFault`, from the program's error
  state; the cycle ends at the entry state. -/
  | undefined (sF sX sExec tU : State) (drawn : ArmFull.__InstrEnc × BitVec 32) (w : BitVec 32)
      (d : DecodedForm inv) (c : Case d.witness.spec.Fields) (e : ArmFull.exception)
      (hexec : ReachExec s sF sX drawn w)
      (hform : ExecForm real inv w sX sExec d c)
      (hrun : (c.prog real d.fields).run sExec = .error (.User e) tU)
      (hkind : (ArmFull.Functions.IsUNDEFINED e || ArmFull.Functions.IsUNPREDICTABLE e) = true)
      (hseg : execHandler drawn.1 drawn.2 e tU = .error (.User (.Error_ExceptionTaken ())) t)
      (hout : ExceptionOutcomeFrom [] .undefined tU t) : SyncEntry real inv s t .undefined

/-- An exception outcome of the cycle: an interrupt measured from `s` (the draws keep the registers
and `topHandler` skips `userEnd`), or a synchronous entry of this run. -/
def CycleExc (real : Type) [Sail.SailReal real] (inv : InventoryWitnesses) (s t : State) (cls :
    ExceptionClass) : Prop :=
  ((cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls s t) ∨ SyncEntry real inv s t
      cls

/-- Every outcome of `__TopLevel ()` from a `UserReadyCycle` state (combined S3 amendment,
2026-12-09;
AMENDMENT (signed by Doug 2026-12-10): early-end disjunct on `.instr` for EL0 `EndOfInstruction ()`
    forms;
AMENDMENT (signed by Doug 2026-12-10): executing form `d` reached directly or via SEE retry
    (`ExecForm`)). -/
inductive CycleOutcome (real : Type) [Sail.SailReal real] (inv : InventoryWitnesses) (s t : State) :
    Prop where
  | instr
      (w : BitVec 32) (sFetch sX sExec sMid : State)
      (d : DecodedForm inv)
      (c : Case d.witness.spec.Fields)
      (hform : ExecForm real inv w sX sExec d c)
      (hfetch : ArmFull.Functions.__FetchInstr s.regs._PC s = .ok (.__A64, w) sFetch)
      (hexec : ∃ sF drawn, ReachExec s sF sX drawn w)
      (hmid : (c.prog real d.fields).run sExec = .ok () sMid ∨
        ((c.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid ∧
          sMid.regs.PSTATE.EL = 0#2))
      (hend : EndOfInstructionPost sMid t)
      (hfinalEL : t.regs.PSTATE.EL = 0#2)
  | exc (cls : ExceptionClass) (h : CycleExc real inv s t cls)

/-- The conclusion of signed S3 (`s3_topLevel_cycle` / `s3_topLevel_cycle_classified`), verbatim. -/
def S3Conclusion (real : Type) [Sail.SailReal real] (inv : InventoryWitnesses) (s : State) (c :
    Translate.Cfg)
    (acc : ArmFull.AccessDescriptor) : Prop :=
  (∀ err t, (ArmFull.Functions.__TopLevel (real := real) () : ArmFull.SailM Unit) s ≠ .error err t)
      ∧
  ∃ t : State,
    (ArmFull.Functions.__TopLevel (real := real) () : ArmFull.SailM Unit) s = .ok () t ∧
    CycleOutcome real inv s t ∧
    ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
        alt.outcome = .fault k lvl) →
      ∃ cls, CycleExc real inv s t cls ∧
        (cls = .instrAbort ∨ cls = .alignment ∨ cls = .irq ∨ cls = .fiq ∨ cls = .serror)) ∧
    (ArmFull.Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))

end IsaWitness.Std.Cycle

-- source: IsaWitness/Std/Cycle/Proof/S3Words.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

/-- A 128-bit LDXP/LDAXP word with `Rt = Rt2`: the trigger of `ModelDefect.ldxpOverlap128` (the
model resolves
`Unpredictable_LDPOVERLAP` to `Constraint_UNKNOWN` and then fails `assert (datasize == 32 ||
    datasize == 64)` with
`datasize = 128`). The mask `0xFFFF0000` fixes LDXP/LDAXP (`o0`, bit 15, free) with `sz = 1` (bit
    30); `Rt` is bits
4..0 and `Rt2` bits 14..10. -/
def LdxpOverlap128Word (w : BitVec 32) : Bool :=
  (w &&& 0xFFFF0000#32 == 0xC87F0000#32) && (w.extractLsb' 0 5 == w.extractLsb' 10 5)

/-- AMENDMENT (signed by Doug 2026-12-10): a system-instruction word (`MRS`/`MSR`/`SYS`/`SYSL`, bits
31:22 =
`1101010100`, or the 128-bit `MRRS`/`MSRR`/`SYSP`, bits 31:22 = `1101010101`) whose `op0` (bits
    20:19) is `01` or `11`
and whose `CRn` (bits 15:12) is `1011` or `1111`: the IMPLEMENTATION DEFINED system register /
    operation space. -/
def ImpDefSysWord (w : BitVec 32) : Bool :=
  ((w &&& 0xFFC00000#32 == 0xD5000000#32) || (w &&& 0xFFC00000#32 == 0xD5400000#32)) &&
    (w.extractLsb' 19 1 == 1#1) &&
    (w.extractLsb' 12 4 == 0b1011#4 || w.extractLsb' 12 4 == 0b1111#4)

/-- AMENDMENT (signed by Doug 2026-12-10): the `ESB` hint word (`HINT #16`). -/
def EsbWord (w : BitVec 32) : Bool := w == 0xD503221F#32

/-- AMENDMENT (signed by Doug 2026-12-10): the `vESB` branch of `ESB` is active: EL2 enabled,
`HCR_EL2.TGE = 0`,
`HCR_EL2.AMO = 1` and `HCR_EL2.VSE = 1` (the model's `vSEI_pending` in `AArch64_vESBOperation`). -/
def VEsbActive (r : ArmFull.Regs) : Bool :=
  SimdAccess.el2At r && ArmFull.Functions._get_HCR_EL2_Type_TGE (ArmFull.Register.HCR_EL2.get r) ==
      0#1 &&
    ArmFull.Functions._get_HCR_EL2_Type_AMO (ArmFull.Register.HCR_EL2.get r) == 1#1 &&
        ArmFull.Functions._get_HCR_EL2_Type_VSE (ArmFull.Register.HCR_EL2.get r) == 1#1

/-- The LS64 forms (64-byte single-copy-atomic accesses, outside L1's translation scope). -/
@[expose] def ls64Forms : List Form :=
  [.«ld64b_aarch64_instrs_memory_atomicops_ld_acc»,
      .«st64b_aarch64_instrs_memory_atomicops_st_acc_st64b»,
   .«st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv»,
       .«st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0»]

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartStmts.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

/-- The final EDSCR status conjunct of S3. -/
def EdscrOk (t : State) : Prop :=
  (ArmFull.Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))

end IsaWitness.Std.Cycle.Proof
