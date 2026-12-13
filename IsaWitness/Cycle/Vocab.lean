/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import CycleDeps
meta import Lean

open Lean Elab Term Meta in
/-- Enumerates the constructors of `IsaWitness.Std.Form` (from the old `Cycle.AllForms.Defs`; moves
to Base or
Tactics when lane-c/pipeline land it). -/
local elab "gen_all_forms%" : term => do
  let .inductInfo info ← getConstInfo ``IsaWitness.Std.Form
    | throwError "expected inductive type IsaWitness.Std.Form"
  let formTy := Lean.mkConst ``IsaWitness.Std.Form
  let nilExpr := mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) formTy
  let consFn := mkApp (Lean.mkConst ``List.cons [Lean.Level.zero]) formTy
  let listExpr := info.ctors.foldr (fun ctor acc => mkApp2 consFn (Lean.mkConst ctor) acc) nilExpr
  return listExpr

@[expose] public section

/-! # Cycle.Vocab: foundational (statements only; text verbatim from the
signed-statement reference set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: IsaWitness/Std/Cycle/AllForms/Defs.lean
namespace IsaWitness.Std.Cycle
open Lean Elab Term Meta

/-- All 786 constructors of `IsaWitness.Std.Form`, generated mechanically from the inductive type.
-/
def allForms : List Form := gen_all_forms%

/-- Computable bit-pattern check for whether a 32-bit A64 word `w` matches form `f`. -/
def matchesForm (f : Form) (w : BitVec 32) : Bool :=
  (w &&& f.mask == f.value) && f.reserved.all (fun c => w &&& c.1 != c.2)

end IsaWitness.Std.Cycle

-- source: IsaWitness/Std/Cycle/Defs/Defs.lean
namespace IsaWitness.Std.Cycle
open IsaWitness.Std

/-- Candidate software-configured system-register atoms (`Atom` vocabulary) NOT determined by
`MatchesChipFull`. Every atom is a pure Arm architectural control bit; in Phase 1, each atom kept by
the
pilot proof receives a negative control and a satisfiability witness together with `UserReadyCycle`.
-/
def kernelMaintainedCfgAtoms : Ctx :=
  [ .sys32 ._EDSCR 14 1 0#1,
    .sys32 ._EDSCR 21 1 0#1,
    .sys32 .EDESR 0 32 0#32,
    .sys32 ._EDECCR 0 32 0#32,
    .sys64 .OSECCR_EL1 0 32 0#32,
    .sys32 .EDECR 0 1 0#1,
    .sys32 .EDECR 1 1 0#1,
    .sys32 .EDECR 2 1 0#1,
    .sys32 .EDECR 4 1 0#1,
    .sys64 .MDSCR_EL1 0 1 0#1,
    .sys64 .MDSCR_EL1 15 1 0#1,
    .sys64 .PMBLIMITR_EL1 0 1 0#1,
    .sys64 .PMSCR_EL1 0 1 0#1,
    .sys64 .PMSCR_EL2 0 1 0#1,
    .sysBool .SPESampleInFlight false,
    .sys64 .BRBCR_EL1 0 1 0#1,
    .sys64 .BRBCR_EL2 0 1 0#1
  ]

/-- `EL0E0pd1` (below) on the registers it reads: the implemented features, SCR_EL3, SCR, HCR_EL2
(what
`ELIsInHost(EL0)` reads) and the two TCRs. -/
def EL0E0pd1Of (fi : Vector Bool 259) (scr3 hcr tcr1 tcr2 : BitVec 64) (scr : BitVec 32) : Prop :=
  let d : ArmFull.Regs := default
  let r : ArmFull.Regs := { d with
    FeatureImpl := fi
    bank_BitVec_64 := ((((d.bank_BitVec_64.set .SCR_EL3 scr3).set .HCR_EL2 hcr).set .TCR_EL1
        tcr1).set .TCR_EL2 tcr2)
    bank_BitVec_32 := d.bank_BitVec_32.set .SCR scr }
  featureAt r .FEAT_E0PD = true ∧
    if (Regime.elIsInHost0 { (default : State) with regs := r }).1 then
      ArmFull.Functions._get_TCR_EL2_Type_E0PD1 tcr2 = 1#1
    else
      ArmFull.Functions._get_TCR_EL1_Type_E0PD1 tcr1 = 1#1

/-- The kernel denies EL0 access to the upper (TTBR1) VA range: FEAT_E0PD is implemented (without it
the bit is
RES0 and the walk ignores it) and `E0PD1 = 1` in the TCR that the ArmFull.Functions.EL0 translation
    regime uses. That is TCR_EL2 when ArmFull.Functions.EL0 is in the ArmFull.Functions.EL2&0 host
        regime (`elIsInHost0`, i.e. FEAT_VHE, ArmFull.Functions.EL2 enabled,
HCR_EL2.{E2H,TGE} = 11), and TCR_EL1 otherwise.

Decision 178 (Doug review). `E0PD1` makes every ArmFull.Functions.EL0 access to a VA with
    ArmFull.bit 55 set take a level-0 translation fault,
with no walk and no descriptor update (`Translate.translate`, the `e0pd` arm). That is what retires
    the VA-range
straddle scope row (plan item 3.6). Without it, the straddle closer would need facts about the
    kernel's own TTBR1
tables. It is the same class as the PMSCR/BRBCR atoms: a control-register value the kernel sets at
    boot and keeps.
It is regime-aware rather than an atom because in the ArmFull.Functions.EL2&0 host regime the
    kernel's TCR is TCR_EL2 (its TCR_EL1
writes are redirected there under E2H), and TCR_EL1 then belongs to guests and is not
    kernel-maintained.
Evidence on GB10 (measured 2026-12-11, kernel 7.0.0-1019-nvidia, current boot 2026-10-25): the
    kernel is built
with CONFIG_ARM64_E0PD=y and its boot log reports 'CPU features: detected: E0PD'; the capability's
    enable hook
cpu_enable_e0pd sets TCR_E0PD1 through tcr_el1, which under E2H is TCR_EL2. This is kernel evidence,
    not a raw TCR
read. ArmFull.Functions.Bit 56 lies outside the measured VHE host TCR mask (`vheTcrMask`); the
    witness fills it as an unmeasured ArmFull.bit
(`vheWitnessChoices.tcrUnmeasured`). Decision 178a. -/
def EL0E0pd1 (r : ArmFull.Regs) : Prop :=
  EL0E0pd1Of r.FeatureImpl (r.bank_BitVec_64 .SCR_EL3) (r.bank_BitVec_64 .HCR_EL2) (r.bank_BitVec_64
      .TCR_EL1)
    (r.bank_BitVec_64 .TCR_EL2) (r.bank_BitVec_32 .SCR)



/-- The software-maintained configuration predicate: the atoms that a chip profile
(`MatchesChipFull`)
does not determine because privileged software sets them before returning to EL0.
Also includes the non-debug `EDSCR.STATUS ∈ {1, 2}` condition (`Halted () = false`). -/
structure KernelMaintainedCfg (r : ArmFull.Regs) : Prop where
  atoms : kernelMaintainedCfgAtoms.Holds r
  edscrNonDebug :
    (Atom.sys32 ._EDSCR 0 6 1#6).holds r = true ∨ (Atom.sys32 ._EDSCR 0 6 2#6).holds r = true
  /-- The kernel keeps the MAIR attribute encodings well formed (amendment F1, Doug 2026-12-09). -/
  mair : MairEncodingsWellFormed r
  /-- EL0 is denied the upper VA range (`EL0E0pd1`, decision 178). -/
  e0pd1 : EL0E0pd1 r

/-- Model assumption: the Sail model's TLB is disabled, so every translation walks the tables. -/
def ModelTlbDisabled (s : State) : Prop := ArmFull.Register.__tlb_enabled.get s.regs = false

/-- Model assumption: the Sail model's emulator termination opcode is unset (amendment F3, Doug
2026-12-09). -/
def ModelEmulatorOff (s : State) : Prop := ArmFull.Register.__emulator_termination_opcode.get s.regs
    = none

/-- L1 cycle configuration (`Cfg`): software-maintained quiet controls together with the existing L1
debug/profiling-off, exception-catch-quiet, and cycle-readiness contracts. -/
structure Cfg (s : State) : Prop where
  software : KernelMaintainedCfg s.regs
  debugOff : Debug.Off s
  catchQuiet : Exception.CatchQuiet s
  cycleReady : CycleReady s.regs

/-- `UserReadyCycle s`: `UserReady` without the form-specific `SEE` latch (`seeLt`/`seeGe`), plus
`Cfg`
and cycle-boundary invariants (`SEE < 0`, no active TME transaction). -/
structure UserReadyCycle (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noAArch32Above :
    featureAt s.regs .FEAT_AA32EL1 = false ∧
    featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  implementationParameters : ImplementationParametersWellFormed s.regs
  securityEncoding : SecurityEncodingValid s.regs
  census : CensusReady s.regs
  /-- Clean cycle-boundary SEE latch (replaces form-specific `seeLt`/`seeGe` of `UserReady`). -/
  seeClean : ArmFull.Register.SEE.get s.regs < 0
  /-- No transactional memory transaction in progress (`EntryCtx.noTx`). -/
  noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0
  /-- Named quiet cycle configuration. -/
  cfg : Cfg s

/-- The architectural exception classes reported by the cycle theorem (S3(b)). -/
inductive ExceptionClass where
  | svc
  | instrAbort
  | dataAbort
  | undefined
  | alignment
  | irq
  | fiq
  | serror
  | debug
  | otherSync
  deriving DecidableEq, Repr

/-- Deterministic classification of every `ArmFull.Exception` into an `ExceptionClass`. -/
def ExceptionClass.ofException : ArmFull.Exception → ExceptionClass
  | .Exception_SupervisorCall => .svc
  | .Exception_InstructionAbort => .instrAbort
  | .Exception_DataAbort | .Exception_NV2DataAbort => .dataAbort
  | .Exception_Uncategorized => .undefined
  | .Exception_PCAlignment | .Exception_SPAlignment => .alignment
  | .Exception_IRQ => .irq
  | .Exception_FIQ => .fiq
  | .Exception_SError => .serror
  | .Exception_Breakpoint | .Exception_SoftwareStep | .Exception_Watchpoint
  | .Exception_NV2Watchpoint | .Exception_SoftwareBreakpoint | .Exception_VectorCatch => .debug
  | _ => .otherSync

/-- AMENDMENT (signed by Doug 2026-12-10): EL3 synchronous target uses `FAR_EL3`. -/
def farOf (el : BitVec 2) : ArmFull.Bank_BitVec_64 :=
  if el = 3#2 then .FAR_EL3 else if el = 2#2 then .FAR_EL2 else .FAR_EL1

/-- Exception types whose entry writes `FAR_ELx` with `rec.vaddress`. -/
def ExceptionClass.writesFar : ExceptionClass → Bool
  | .instrAbort | .dataAbort | .alignment => true
  | _ => false

/-- Core S6 exception-entry receipt (from `Exception.Iesb.Receipt`: EL, ELR, SPSR, ESR, PC=VBAR+off,
PSTATE, footprint restore, memory and tag preservation). -/
def ExceptionReceiptOutcome (cls : ExceptionClass) (s t : State) : Prop :=
  ∃ (el : BitVec 2) (rec : ArmFull.ExceptionRecord) (ret : BitVec 64) (off : Int),
    (el = 1#2 ∨ el = 2#2) ∧
    cls = ExceptionClass.ofException rec.exceptype ∧
    t.regs.PSTATE.EL = el ∧
    Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off s t

/-- Read a 4-byte little-endian instruction word from `mem` at physical address `pa`. -/
def readWordLE (mem : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) : BitVec 32 :=
  let b0 : BitVec 32 := (mem.getD pa 0).zeroExtend 32
  let b1 : BitVec 32 := (mem.getD (pa + 1) 0).zeroExtend 32
  let b2 : BitVec 32 := (mem.getD (pa + 2) 0).zeroExtend 32
  let b3 : BitVec 32 := (mem.getD (pa + 3) 0).zeroExtend 32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Stage-1 translation outcome parameter for instruction fetch (in the same parameter shape as
`Std.Mem.Store.SingleLoad`): either mapped+executable (bytes present, non-MMIO) or a stage-1
translation/permission/access-flag fault. -/
inductive FetchTranslationOutcome (s : State) (pc : BitVec 64) (c : Translate.Cfg) (acc :
    ArmFull.AccessDescriptor) : Prop where
  /-- Mapped and executable: every walk alternative succeeds with a valid PA and 4 present RAM
  bytes. -/
  | mapped
      (inScope : Translate.InScope s pc acc c)
      (memPremises : Mem.Store.MemPremises s)
      (allOk : ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
          pc).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
          (∀ i < 4, ((Translate.applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome))
  /-- Stage-1 translation or permission fault: every walk alternative faults with `(k, lvl)`. -/
  | fault (k : Translate.FaultKind) (lvl : Nat)
      (inScope : Translate.InScope s pc acc c)
      (memPremises : Mem.Store.MemPremises s)
      (allFault : ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
          pc).alts,
        alt.outcome = .fault k lvl)

/-- The exact post-`sailTryCatch` epilogue of `__InstructionExecute`
(`model/ArmFull/Fn/M1554.lean:326-358`). -/
noncomputable def endOfInstruction : ArmFull.SailM Unit := do
  ArmFull.Functions.SPEPostExecution ()
  ArmFull.writeReg ArmFull.Register.InGuardedPage false
  let isEret ← ArmFull.Functions.AArch64_ExecutingERETInstr ()
  if !isEret then
    let ps ← ArmFull.readReg ArmFull.Register.PSTATE
    let bt ← ArmFull.readReg ArmFull.Register.BTypeNext
    ArmFull.writeReg ArmFull.Register.PSTATE { ps with BTYPE := bt }
  ArmFull.writeReg ArmFull.Register.BTypeNext 0b00#2
  let btaken ← ArmFull.readReg ArmFull.Register.__BranchTaken
  if !btaken then
    let pc ← ArmFull.readReg ArmFull.Register._PC
    let len ← ArmFull.Functions.ThisInstrLength ()
    ArmFull.writeReg ArmFull.Register._PC (Sail.BitVec.extractLsb (Sail.BitVec.addInt pc
        (ArmFull.Functions.fdiv_int len 8)) 63 0)
  let advIT ← ArmFull.readReg ArmFull.Register.ShouldAdvanceIT
  if advIT then ArmFull.Functions.AArch32_ITAdvance ()
  let advSS ← ArmFull.readReg ArmFull.Register.ShouldAdvanceSS
  if advSS then ArmFull.Functions.SSAdvance ()

/-- Postcondition of end-of-instruction bookkeeping (S5) for an A64 instruction (`__ThisInstrEnc =
__A64`,
`ShouldAdvanceIT = false`) under `Cfg`. -/
structure EndOfInstructionPost (s t : State) : Prop where
  pcAdvance :
    t.regs._PC = if ArmFull.Register.__BranchTaken.get s.regs then s.regs._PC else s.regs._PC + 4#64
  btypeUpdate :
    ((ArmFull.Register.__ThisInstr.get s.regs).extractLsb' 12 20 ≠ 0b11010110100111110000#20) →
    t.regs.PSTATE.BTYPE = ArmFull.Register.BTypeNext.get s.regs
  btypeNextZero : ArmFull.Register.BTypeNext.get t.regs = 0b00#2
  notGuarded : ArmFull.Register.InGuardedPage.get t.regs = false
  elPreserved : t.regs.PSTATE.EL = s.regs.PSTATE.EL
  memPreserved : t.mem = s.mem
  tagsPreserved : t.tags = s.tags
  choicePreserved : t.choiceState = s.choiceState

/-- The inventory of proved form witnesses (`Std/Forms`: currently 785/786 complete;
`fsqrt_float_aarch64_instrs_float_arithmetic_unary` is tracked as a Phase-1 item).
Partial so the type is inhabited today without any unsatisfiable totality assumption. -/
abbrev InventoryWitnesses := (f : Form) → Option (FormWitness f)

/-- The named exclusion from the witnessed inventory (Doug, 2026-12-09, option B): the single form
`fsqrt_float_aarch64_instrs_float_arithmetic_unary` has no `FormWitness`, so every instance of
`InventoryWitnesses` maps it to `none` (785/786 forms witnessed).

Reason: its model pipeline calls `sqrt_real`, and the pinned `SailReal.sqrt?` is partial by design.
An inexact root raises the Sail-internal `RealInexact` error for every partial lawful carrier
(`UserView.fsqrt_two_realInexact`, at `Rat` on the operand 2.0), and a `Prog` cannot express that
error without a `Schema` change. S7b and S3 handle the form through their partial-`inv`
hypotheses. To be revisited (option A, a `ModelDefect` case for `RealInexact`) after the rest of L1.
-/
def excludedForms : List Form := [.«fsqrt_float_aarch64_instrs_float_arithmetic_unary»]

/-- A decoded instruction word paired with its inventory form, proved witness, and field value. -/
structure DecodedForm (inv : InventoryWitnesses) where
  form : Form
  witness : FormWitness form
  inInv : inv form = some witness
  fields : witness.spec.Fields

/-- Computable first-match scan over the `Std.Inventory.Form` table using
`Form.mask/value/reserved`. -/
def classifyForm (w : BitVec 32) : Option Form :=
  allForms.find? (fun f => matchesForm f w)

/-- **S7 (Generic word classifier).**
Scans the `Std.Inventory.Form` table via `classifyForm`, looks up the form's witness in `inv`, and
extracts the decoded field value using `FormSpec.encode_onto`. Pure L1: words and forms only. -/
@[expose] noncomputable def classify (inv : InventoryWitnesses) (w : BitVec 32) :
    Option (DecodedForm inv) :=
  match classifyForm w with
  | none => none
  | some f =>
      match hinv : inv f with
      | none => none
      | some W =>
          if hm : w &&& f.mask = f.value ∧ ∀ c ∈ f.reserved, w &&& c.1 ≠ c.2 then
            some ⟨f, W, hinv, Classical.choose (W.spec.encode_onto w hm.1 hm.2)⟩
          else none

/-- Full S6 exception-entry outcome (core `Exception.Iesb.Receipt` plus `FAR_ELx = rec.vaddress`
for FAR-writing classes). Verbatim from frozen S6/S3 statements. -/
def ExceptionOutcome (cls : ExceptionClass) (s t : State) : Prop :=
  ∃ (el : BitVec 2) (rec : ArmFull.ExceptionRecord) (ret : BitVec 64) (off : Int),
    (el = 1#2 ∨ el = 2#2) ∧
    cls = ExceptionClass.ofException rec.exceptype ∧
    t.regs.PSTATE.EL = el ∧
    Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off s t ∧
    (IsaWitness.Std.Exception.reportsFar rec.exceptype = true → t.regs.bank_BitVec_64 (farOf el) =
        rec.vaddress)

end IsaWitness.Std.Cycle

-- source: IsaWitness/Std/Cycle/DataMemory.lean
namespace IsaWitness.Std.Cycle
open IsaWitness.Std

/-- Backed RAM: a byte the model's memory holds, outside the MMIO pages. -/
def BackedRam (s : State) (a : Nat) : Prop := (s.mem.get? a).isSome ∧ Translate.isMMIO a = false

/-- The base of the 4 KiB physical page containing `pa`. -/
def pageBase (pa : Nat) : Nat := pa / 4096 * 4096

/-- **Data-memory backing** (kernel-maintained; S3 amendment, signed by Doug as option 1). -/
structure DataMemoryBacked (s : State) : Prop where
  cfg : ∀ va : BitVec 64, (Translate.cfgAt s va).isSome
  walkBacked : ∀ (va : BitVec 64) c, Translate.cfgAt s va = some c → ∀ a : Translate.Access, a.fetch
      = false →
    ∀ d ∈ (Translate.translate c (Translate.memOf s) a va).reads, ∀ i < 8, BackedRam s (d + i)
  pageBacked : ∀ (va : BitVec 64) c, Translate.cfgAt s va = some c → ∀ a : Translate.Access, a.fetch
      = false →
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) a va).alts, ∀ pa attrs nG gp, alt.outcome =
        .ok pa attrs nG gp →
      pageBase pa + 4096 ≤ 2 ^ 56 ∧ ∀ i < 4096, BackedRam s (pageBase pa + i)
  tablesProtected : ∀ (va : BitVec 64) c, Translate.cfgAt s va = some c → ∀ a : Translate.Access,
    a.fetch = false → a.write = true →
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) a va).alts, ∀ pa attrs nG gp, alt.outcome =
        .ok pa attrs nG gp →
    ∀ (va' : BitVec 64) c', Translate.cfgAt s va' = some c' → ∀ a' : Translate.Access,
    ∀ d ∈ (Translate.translate c' (Translate.memOf s) a' va').reads, pageBase (d + 7) ≠ pageBase pa
        ∧
      pageBase d ≠ pageBase pa
  littleEndian : ∀ k : ArmFull.AccessType, Translate.runVal (ArmFull.Functions.BigEndian k) s = some
      false

end IsaWitness.Std.Cycle

-- source: IsaWitness/Std/Cycle/OutcomeFootprint.lean
namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView

/-- AMENDMENT (signed by Doug 2026-12-10): internal non-architectural / monitor registers written by
a
program's calls on a path before a later call can take an exception (`.setExclusive` writes
`__ExclusiveMonitorSet` before `LDXR`/`LDXP` loads; `.pac` writes QARMA scratch `RC` before
`LDRAA`/`LDRAB` loads; `.timedWait` (WFET / WFIT) writes the wait state on normal return: decision
    165, cleanup
3.4). Complete across all 35 `CallKind`s: every other call kind either writes no registers on normal
    return or is
terminal. -/
@[expose] def callKindWrites : CallKind → Footprint
  | .setExclusive => [.bBool .«__ExclusiveMonitorSet»]
  | .pac => [.field .RC]
  -- decision 112 / pipeline item 6: `.profile` is called mid-program (takenTail BRBE/SPE,
  -- Branch/Address,
  -- ConditionalCore, IsbBody) and writes the cycle-ambient profiling state (`profAmbient =
  -- CycleAmbient.tail`)
  | .profile => CycleAmbient.tail
  -- cleanup 3.4: the wait state (`S3TimedWaitCall.waitStateLocs`), all already in `takenLocs`
  | .timedWait => [.bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep, .bBitVec_32
      ._DormantCtlReg]
  | _ => []

/-- The union of `callKindWrites` over a form's declared calls (deduplicated). -/
def callWrites (cs : List CallKind) : Footprint :=
  (cs.flatMap callKindWrites).eraseDups

/-- DECISION (A) (boss 2026-12-11, strictly stronger receipt; for signature in l6-2's batch 2): the
locations a census
program may leave changed when it takes an exception: every GPR and Z register, the census data
    locations, and the
branch bookkeeping (`_PC`, `Branchtypetaken`, `__BranchTaken`, `BTypeNext`: BTI, decision 159.2).
    Equal to `S3Exact.s3DataLocs ++ branchLocs`
(`S3CensusFp.censusLocs_eq_taken`). -/
@[expose] def takenLocs : Footprint :=
  ((List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z ++
    [.bInt .SEE, .bBitVec_8 .SPESampleSubclass, .bBitVec_2 .SPESampleClass, .bBool
        .SPESampleSubclassValid,
     .field .SP_EL0, .field .FPSR, .nzcv, .bBitVec_64 .SPESampleEvents, .field .SPESampleOpType,
     .bBitVec_64 .GCSPR_EL0, .field .BTypeCompatible,
     -- EL0-writable system state (sys forms, rows 5-8): PSTATE masks and controls (entry reads, so
     -- T-mode only)
     .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .DIT, .pstate .SSBS, .pstate .TCO,
     .field .FPCR, .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDR2_EL0,
     .bBitVec_64 .PMCR_EL0, .bBitVec_64 .PMSELR_EL0, .bBitVec_64 .PMCCNTR_EL0, .bBitVec_64
         .PMCNTENSET_EL0,
     .bBitVec_64 .PMOVSCLR_EL0, .bBitVec_64 .PMCCFILTR_EL0, .bBitVec_64 .PMSWINC_EL0, .bBitVec_64
         .PMXEVCNTR_EL0,
     .bVector_BitVec_64_32 .PMEVCNTR_EL0, .bBitVec_64 .CNTV_CTL_EL0, .bBitVec_64 .CNTV_CVAL_EL0,
     .bBitVec_64 .CNTP_CTL_EL0, .bBitVec_64 .CNTP_CVAL_EL0, .bInt .__clock_divider, .bInt
         .__last_cycle_count,
     -- exclusive monitor and wait state (ct-1)
     .bBool .__ExclusiveMonitorSet, .bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool
         .IsWFIsleep,
     .bBitVec_32 ._DormantCtlReg, .field .RC,
     -- EL0 MSR targets (decision 184, cleanup 3.3): SCXTNUM_EL0, DBGDTRTX_EL0
     .bBitVec_64 .SCXTNUM_EL0, .bBitVec_64 .DBGDTRTX_EL0,
     -- EL0 CNTP_* / CNTV_* under VHE redirection (E2H = TGE = 1) write the EL2 timers (decision
     -- 209)
     .bBitVec_64 .CNTHP_CTL_EL2, .bBitVec_64 .CNTHP_CVAL_EL2, .bBitVec_64 .CNTHV_CTL_EL2,
         .bBitVec_64 .CNTHV_CVAL_EL2,
     .bBitVec_64 .CNTHPS_CTL_EL2, .bBitVec_64 .CNTHPS_CVAL_EL2, .bBitVec_64 .CNTHVS_CTL_EL2,
         .bBitVec_64 .CNTHVS_CVAL_EL2]) ++
    [.field ._PC, .field .Branchtypetaken, .field .«__BranchTaken», .field .BTypeNext]

/-- A form's declared writes restricted to `takenLocs`: the pre-entry register writes of a taken
exception. -/
@[expose] def takenWrites (ws : List Loc) : Footprint :=
  ws.filter (fun l => decide (l ∈ takenLocs))

end IsaWitness.Std.Cycle

-- source: IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean
namespace IsaWitness.Std
open IsaWitness.Std IsaWitness.Std.UserView

/-- The call-argument condition `Q` holds at every call, under the guard the path to it establishes:
a `peek`
fixes the value read, a `test` records which branch was taken (as: some state with these registers
    takes it), and a
register update forgets the guard; after a call the guard is the exact post-state of a run of the
    call returning
`v` from a guarded state (so after an always-erroring call it is `False`). Draw steps keep it (they
    keep the
registers). -/
@[expose] def Prog.CallArgs (Q : ∀ {α : Type}, State → Call α → Prop) : (ArmFull.Regs → Prop) → Prog
    → Prop
  | _, .done => True
  | G, .setRegs g _ _ k => Prog.CallArgs Q (fun r => ∃ s : State, G s.regs ∧ r = g s s.regs) k
  | G, .bump _ k => Prog.CallArgs Q G k
  | G, .skip _ k => Prog.CallArgs Q G k
  | G, .peek f k => ∀ v, Prog.CallArgs Q (fun r => G r ∧ f r = v) (k v)
  | G, .choose _ _ k => ∀ v, Prog.CallArgs Q G (k v)
  | G, .test c t e =>
      Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = true) t ∧
        Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = false) e
  | G, .call c k => (∀ s, G s.regs → Q s (c s)) ∧
      ∀ v, Prog.CallArgs Q (fun r => ∃ s t, G s.regs ∧ (c s).run s = .ok v t ∧ t.regs = r) (k v)
  | _, .raise _ => True

end IsaWitness.Std
