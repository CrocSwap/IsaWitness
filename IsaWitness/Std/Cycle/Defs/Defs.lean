/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Schema
public import IsaWitness.Std.Base.Readiness.Cycle
public import IsaWitness.Std.Arch.Debug.Internal.OffStmt
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Std.Kit.Translate.Internal.Equiv
public import IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.Std.Cycle.AllForms.Defs
public import IsaWitness.Std.Base.Regime.Defs

/-!
# L1 Cycle Layer: Sorry-Free Definitions (Mirror of Frozen `Statements.lean`)

Provides the exact types and predicates of `IsaWitness.Std.Cycle.Statements` without the Phase-0
`sorry` theorem placeholders, so Phase-1 proof modules compile under `-EhasSorry`.
-/
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Cycle
set_option autoImplicit false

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

/-- `EL0E0pd1` (below) on the registers it reads: the implemented features, SCR_EL3, SCR, HCR_EL2 (what
`ELIsInHost(EL0)` reads) and the two TCRs. -/
def EL0E0pd1Of (fi : Vector Bool 259) (scr3 hcr tcr1 tcr2 : BitVec 64) (scr : BitVec 32) : Prop :=
  let d : Regs := default
  let r : Regs := { d with
    FeatureImpl := fi
    bank_BitVec_64 := ((((d.bank_BitVec_64.set .SCR_EL3 scr3).set .HCR_EL2 hcr).set .TCR_EL1 tcr1).set .TCR_EL2 tcr2)
    bank_BitVec_32 := d.bank_BitVec_32.set .SCR scr }
  featureAt r .FEAT_E0PD = true ∧
    if (Regime.elIsInHost0 { (default : State) with regs := r }).1 then
      _get_TCR_EL2_Type_E0PD1 tcr2 = 1#1
    else
      _get_TCR_EL1_Type_E0PD1 tcr1 = 1#1

/-- The kernel denies EL0 access to the upper (TTBR1) VA range: FEAT_E0PD is implemented (without it the bit is
RES0 and the walk ignores it) and `E0PD1 = 1` in the TCR that the EL0 translation regime uses. That is TCR_EL2 when EL0 is in the EL2&0 host regime (`elIsInHost0`, i.e. FEAT_VHE, EL2 enabled,
HCR_EL2.{E2H,TGE} = 11), and TCR_EL1 otherwise.

Decision 178 (Doug review). `E0PD1` makes every EL0 access to a VA with bit 55 set take a level-0 translation fault,
with no walk and no descriptor update (`Translate.translate`, the `e0pd` arm). That is what retires the VA-range
straddle scope row (plan item 3.6). Without it, the straddle closer would need facts about the kernel's own TTBR1
tables. It is the same class as the PMSCR/BRBCR atoms: a control-register value the kernel sets at boot and keeps.
It is regime-aware rather than an atom because in the EL2&0 host regime the kernel's TCR is TCR_EL2 (its TCR_EL1
writes are redirected there under E2H), and TCR_EL1 then belongs to guests and is not kernel-maintained.
Evidence on GB10 (measured 2026-12-11, kernel 7.0.0-1019-nvidia, current boot 2026-10-25): the kernel is built
with CONFIG_ARM64_E0PD=y and its boot log reports 'CPU features: detected: E0PD'; the capability's enable hook
cpu_enable_e0pd sets TCR_E0PD1 through tcr_el1, which under E2H is TCR_EL2. This is kernel evidence, not a raw TCR
read. Bit 56 lies outside the measured VHE host TCR mask (`vheTcrMask`); the witness fills it as an unmeasured bit
(`vheWitnessChoices.tcrUnmeasured`). Decision 178a. -/
def EL0E0pd1 (r : Regs) : Prop :=
  EL0E0pd1Of r.FeatureImpl (r.bank_BitVec_64 .SCR_EL3) (r.bank_BitVec_64 .HCR_EL2) (r.bank_BitVec_64 .TCR_EL1)
    (r.bank_BitVec_64 .TCR_EL2) (r.bank_BitVec_32 .SCR)

/-- `EL0E0pd1` reads only `FeatureImpl`, SCR_EL3, SCR, HCR_EL2, TCR_EL1 and TCR_EL2. -/
theorem EL0E0pd1.congr {r1 r2 : Regs} (hf : r2.FeatureImpl = r1.FeatureImpl)
    (hscr3 : r2.bank_BitVec_64 .SCR_EL3 = r1.bank_BitVec_64 .SCR_EL3)
    (hhcr : r2.bank_BitVec_64 .HCR_EL2 = r1.bank_BitVec_64 .HCR_EL2)
    (ht1 : r2.bank_BitVec_64 .TCR_EL1 = r1.bank_BitVec_64 .TCR_EL1)
    (ht2 : r2.bank_BitVec_64 .TCR_EL2 = r1.bank_BitVec_64 .TCR_EL2)
    (hscr : r2.bank_BitVec_32 .SCR = r1.bank_BitVec_32 .SCR) (h : EL0E0pd1 r1) : EL0E0pd1 r2 := by
  unfold EL0E0pd1; rw [hf, hscr3, hhcr, ht1, ht2, hscr]; exact h

/-- `EL0E0pd1.congr` when the whole 64-bit bank agrees. -/
theorem EL0E0pd1.congr64 {r1 r2 : Regs} (hf : r2.FeatureImpl = r1.FeatureImpl)
    (h64 : r2.bank_BitVec_64 = r1.bank_BitVec_64) (hscr : r2.bank_BitVec_32 .SCR = r1.bank_BitVec_32 .SCR)
    (h : EL0E0pd1 r1) : EL0E0pd1 r2 :=
  EL0E0pd1.congr hf (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) hscr h

structure KernelMaintainedCfg (r : Regs) : Prop where
  atoms : kernelMaintainedCfgAtoms.Holds r
  edscrNonDebug :
    (Atom.sys32 ._EDSCR 0 6 1#6).holds r = true ∨ (Atom.sys32 ._EDSCR 0 6 2#6).holds r = true
  /-- The kernel keeps the MAIR attribute encodings well formed (amendment F1, Doug 2026-12-09). -/
  mair : MairEncodingsWellFormed r
  /-- EL0 is denied the upper VA range (`EL0E0pd1`, decision 178). -/
  e0pd1 : EL0E0pd1 r

/-- Model assumption: the Sail model's TLB is disabled, so every translation walks the tables. -/
def ModelTlbDisabled (s : State) : Prop := Register.__tlb_enabled.get s.regs = false

/-- Model assumption: the Sail model's emulator termination opcode is unset (amendment F3, Doug 2026-12-09). -/
def ModelEmulatorOff (s : State) : Prop := Register.__emulator_termination_opcode.get s.regs = none

structure Cfg (s : State) : Prop where
  software : KernelMaintainedCfg s.regs
  debugOff : Debug.Off s
  catchQuiet : Exception.CatchQuiet s
  cycleReady : CycleReady s.regs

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
  seeClean : Register.SEE.get s.regs < 0
  noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0
  cfg : Cfg s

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
def farOf (el : BitVec 2) : Bank_BitVec_64 :=
  if el = 3#2 then .FAR_EL3 else if el = 2#2 then .FAR_EL2 else .FAR_EL1

def ExceptionClass.writesFar : ExceptionClass → Bool
  | .instrAbort | .dataAbort | .alignment => true
  | _ => false

/-- Core S6 exception-entry receipt (from `Exception.Iesb.Receipt`: EL, ELR, SPSR, ESR, PC=VBAR+off,
PSTATE, footprint restore, memory and tag preservation). -/
def ExceptionReceiptOutcome (cls : ExceptionClass) (s t : State) : Prop :=
  ∃ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int),
    (el = 1#2 ∨ el = 2#2) ∧
    cls = ExceptionClass.ofException rec.exceptype ∧
    t.regs.PSTATE.EL = el ∧
    Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off s t

def readWordLE (mem : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) : BitVec 32 :=
  let b0 : BitVec 32 := (mem.getD pa 0).zeroExtend 32
  let b1 : BitVec 32 := (mem.getD (pa + 1) 0).zeroExtend 32
  let b2 : BitVec 32 := (mem.getD (pa + 2) 0).zeroExtend 32
  let b3 : BitVec 32 := (mem.getD (pa + 3) 0).zeroExtend 32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

inductive FetchTranslationOutcome (s : State) (pc : BitVec 64) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  | mapped
      (inScope : Translate.InScope s pc acc c)
      (memPremises : Mem.Store.MemPremises s)
      (allOk : ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) pc).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
          (∀ i < 4, ((Translate.applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome))
  | fault (k : Translate.FaultKind) (lvl : Nat)
      (inScope : Translate.InScope s pc acc c)
      (memPremises : Mem.Store.MemPremises s)
      (allFault : ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) pc).alts,
        alt.outcome = .fault k lvl)

noncomputable def endOfInstruction : SailM Unit := do
  SPEPostExecution ()
  writeReg Register.InGuardedPage false
  let isEret ← AArch64_ExecutingERETInstr ()
  if !isEret then
    let ps ← readReg Register.PSTATE
    let bt ← readReg Register.BTypeNext
    writeReg Register.PSTATE { ps with BTYPE := bt }
  writeReg Register.BTypeNext 0b00#2
  let btaken ← readReg Register.__BranchTaken
  if !btaken then
    let pc ← readReg Register._PC
    let len ← ThisInstrLength ()
    writeReg Register._PC (Sail.BitVec.extractLsb (BitVec.addInt pc (fdiv_int len 8)) 63 0)
  let advIT ← readReg Register.ShouldAdvanceIT
  if advIT then AArch32_ITAdvance ()
  let advSS ← readReg Register.ShouldAdvanceSS
  if advSS then SSAdvance ()

structure EndOfInstructionPost (s t : State) : Prop where
  pcAdvance :
    t.regs._PC = if Register.__BranchTaken.get s.regs then s.regs._PC else s.regs._PC + 4#64
  btypeUpdate :
    ((Register.__ThisInstr.get s.regs).extractLsb' 12 20 ≠ 0b11010110100111110000#20) →
    t.regs.PSTATE.BTYPE = Register.BTypeNext.get s.regs
  btypeNextZero : Register.BTypeNext.get t.regs = 0b00#2
  notGuarded : Register.InGuardedPage.get t.regs = false
  elPreserved : t.regs.PSTATE.EL = s.regs.PSTATE.EL
  memPreserved : t.mem = s.mem
  tagsPreserved : t.tags = s.tags
  choicePreserved : t.choiceState = s.choiceState

abbrev InventoryWitnesses := (f : Form) → Option (FormWitness f)

/-- The named exclusion from the witnessed inventory (Doug, 2026-12-09, option B): the single form
`fsqrt_float_aarch64_instrs_float_arithmetic_unary` has no `FormWitness`, so every instance of
`InventoryWitnesses` maps it to `none` (785/786 forms witnessed).

Reason: its model pipeline calls `sqrt_real`, and the pinned `SailReal.sqrt?` is partial by design.
An inexact root raises the Sail-internal `RealInexact` error for every partial lawful carrier
(`UserView.fsqrt_two_realInexact`, at `Rat` on the operand 2.0), and a `Prog` cannot express that
error without a `Schema` change. S7b and S3 handle the form through their partial-`inv`
hypotheses. To be revisited (option A, a `ModelDefect` case for `RealInexact`) after the rest of L1. -/
def excludedForms : List Form := [.«fsqrt_float_aarch64_instrs_float_arithmetic_unary»]

structure DecodedForm (inv : InventoryWitnesses) where
  form : Form
  witness : FormWitness form
  inInv : inv form = some witness
  fields : witness.spec.Fields

def classifyForm (w : BitVec 32) : Option Form :=
  allForms.find? (fun f => matchesForm f w)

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

end IsaWitness.Std.Cycle
end

public section
namespace IsaWitness.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

/-- Full S6 exception-entry outcome (core `Exception.Iesb.Receipt` plus `FAR_ELx = rec.vaddress`
for FAR-writing classes). Verbatim from frozen S6/S3 statements. -/
def ExceptionOutcome (cls : ExceptionClass) (s t : State) : Prop :=
  ∃ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int),
    (el = 1#2 ∨ el = 2#2) ∧
    cls = ExceptionClass.ofException rec.exceptype ∧
    t.regs.PSTATE.EL = el ∧
    Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off s t ∧
    (cls.writesFar = true → t.regs.bank_BitVec_64 (farOf el) = rec.vaddress)

end IsaWitness.Std.Cycle
end
