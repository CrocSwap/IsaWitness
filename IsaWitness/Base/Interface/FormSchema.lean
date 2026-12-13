/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Interface.ModelGen
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormClass

@[expose] public noncomputable section

/-!
# Per-form step schema (v2.5)

A form is an inventory decode root (`Form`, generated). Its encoding pattern, decode clause index,
retry floor and earlier overlapping clauses are definitional. A `FormSpec form` supplies the
encoding fields, an encoder that is injective and onto the form's word space, and a list of cases.
Each case pairs a context hypothesis with an effect program. `StepTheorem` says: for every real
carrier, every encoding, every pc and every state that
* is user-ready for the form (EL0, AArch64, SEE where the model decodes the form), and
* satisfies the case's context atoms, running the model's decoder on the encoding equals running the
case's program (`Prog.run`). The equality covers the full result: outcome, value and every state
component.

The pieces are closed by construction:
* **Context.** A hypothesis is a list of `Atom`s over feature bits and named system registers. No
  GPR, memory or model run can appear. Data-dependent conditions (BTI, SP alignment, FP enable,
  condition codes) are `Prog.test` branches. Every case is satisfiable (`sat`), and the cases cover
  every user-ready state (`covers`).
* **Effects.** `call` takes the fixed `Call` vocabulary: VA memory, exception entry, barrier events,
  and opaque system-register operations, which are flagged as having no step content. `raise` takes
  architectural (`User`) exceptions only.
* **Draws.** `choose` takes an `Undef`: a Sail primitive draw or one of the model's own
  `undefined_T` generators (the closed `ModelGen` list). `bump` is a draw whose value is unused;
  `skip` advances a register-dependent list of such draws (v2.3.1).
* **Encoding.** `encode` lands in the form's pattern, is injective, and is onto the pattern minus
  the earlier overlapping clauses.
* **Frames.** Every `setRegs` carries a canonical `Footprint` (disjoint `Loc`s); `Prog.FramesOK`
  states that restoring it gives back the whole register file. Memory, tags and events change
  only inside calls.
* **Reads.** `reads` lists the locations the program's functions may read (`Prog.Reads`).
* **Outcomes.** An ok result is normal completion; `.error (.User e)` is an exception; a value that
  depends on a `choose` draw is a named residual. `Prog.Safe` gives the per-path conditions under
  which no model-internal error occurs. Each call has a class (`Call.cls`), and the status of that
  class's L1 facts is `CallClass.l1` in `IsaWitness.Std.Arch.L1.Status`; a proved status carries its
  theorem.
-/
open IsaWitness.ModelIface.Model
namespace IsaWitness.Std
open IsaWitness.ModelIface
set_option autoImplicit false
set_option autoImplicit false

/-! ## Register footprints -/

/-! ## Context: user-ready states and closed context atoms -/

/-- Implementation vector lengths accepted by the model, in bits. -/
def ValidImplementedVectorLength (bits : Int) : Prop :=
  bits ∈ ([128, 256, 512, 1024, 2048] : List Int)

/-- The effective non-streaming maximum includes the SME maximum when FA64 is implemented. -/
def maximumNonStreamingVectorLength (r : Regs) : Int :=
  let sve := Register.__max_implemented_sveveclen.get r
  if featureAt r .FEAT_SME_FA64 then
    max sve (Register.__max_implemented_smeveclen.get r)
  else sve

/-- Implementation parameters used by the vector-length guards. The non-streaming query also runs
for AdvSIMD writes with SVE disabled. The streaming maximum is used only when SME is implemented. -/
def ImplementationParametersWellFormed (r : Regs) : Prop :=
  ValidImplementedVectorLength (maximumNonStreamingVectorLength r) ∧
    (featureAt r .FEAT_SME = true →
      ValidImplementedVectorLength (Register.__max_implemented_smeveclen.get r))

/-- (v2.3.1) The model's `HaveEL EL3`. -/
def rmeEL3 (r : Regs) : Bool := featureAt r .FEAT_AA64EL3 || featureAt r .FEAT_AA32EL3

/-- (v2.3.1) The model's `EffectiveSCR_EL3_NS` (through `HaveSecureState`). -/
def effectiveSCR_EL3_NS (r : Regs) : BitVec 1 :=
  if !rmeEL3 r then 0#1
  else if featureAt r .FEAT_RME && !featureAt r .FEAT_SEL2 then 1#1
  else _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r)

/-- (v2.3.1) Under FEAT_RME, the `SCR_EL3.{NSE, NS}` encoding names a security state the model
accepts below EL3. The model's `SecurityStateAtEL` reaches `Unreachable` on `10`, and on `00`
without FEAT_SEL2; every memory access reads the security state. -/
def SecurityEncodingValid (r : Regs) : Prop :=
  featureAt r .FEAT_RME = true →
    let p := _get_SCR_EL3_Type_NSE (Register.SCR_EL3.get r) +++ effectiveSCR_EL3_NS r
    p = 0b01#2 ∨ p = 0b11#2 ∨ (p = 0b00#2 ∧ featureAt r .FEAT_SEL2 = true)

/-- User-level AArch64 execution with a well-formed implementation configuration. The decode latch
is below the clause index and, for a form reached on the SEE retry, at or above the retry floor.
Implementation configuration belongs here and applies to every form uniformly. -/
structure UserReady (f : Form) (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  seeLt : Register.SEE.get s.regs < f.seeIndex
  seeGe : ∀ k, f.seeFloor = some k → k ≤ Register.SEE.get s.regs
  /-- (v2.3) No Exception level above EL0 implements AArch32. With EL0 in AArch64, an AArch32 EL1,
  EL2 or EL3 is an architecturally illegal configuration, on which the model fails an assertion (for
  example in EffectiveTBI). With these features off, the model computes every Exception level as
  AArch64 without reading SCR_EL3 or HCR_EL2. -/
  noAArch32Above : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  implementationParameters : ImplementationParametersWellFormed s.regs
  /-- (v2.3.1) The security-state encoding is one the model accepts (FEAT_RME only). -/
  securityEncoding : SecurityEncodingValid s.regs
  /-- (v2.4) The model-error census readiness atoms (`IsaWitness.Std.Base.Readiness`):
  implementation parameters and register encodings on which a model function would otherwise stop
  with an assertion. -/
  census : CensusReady s.regs

/-- A context atom: a feature bit, an implementation variant bit, a PSTATE field, or a bit field of
a named system register. No GPR, memory, SIMD/FP data or model run can be named. -/
inductive Atom where
  | feature (f : Feature) (on : Bool)
  | variant (i : Fin 16) (on : Bool)
  | pstate (f : PField) (v : BitVec f.width)
  | sys64 (k : Bank_BitVec_64) (lo w : Nat) (v : BitVec w)
  | sys32 (k : Bank_BitVec_32) (lo w : Nat) (v : BitVec w)
  | sys128 (k : Bank_BitVec_128) (lo w : Nat) (v : BitVec w)
  | sysBool (k : Bank_Bool) (on : Bool)
  | sysInt (k : Bank_Int) (v : Int)
  /-- (v2.4) An external signal (debug authentication: DBGEN, SPIDEN, NIDEN, ...). Vocabulary only:
  no readiness atom or discharge may require a particular signal level. -/
  | signal (k : Bank_Signal) (v : Signal)

def Atom.holds : Atom → Regs → Bool
  | .feature f on, r => featureAt r f == on
  | .variant i on, r => r.VariantImplemented[i] == on
  | .pstate f v, r => f.get r.PSTATE == v
  | .sys64 k lo w v, r => (r.bank_BitVec_64 k).extractLsb' lo w == v
  | .sys32 k lo w v, r => (r.bank_BitVec_32 k).extractLsb' lo w == v
  | .sys128 k lo w v, r => (r.bank_BitVec_128 k).extractLsb' lo w == v
  | .sysBool k on, r => r.bank_Bool k == on
  | .sysInt k v, r => r.bank_Int k == v
  | .signal k v, r => r.bank_Signal k == v

/-- A context hypothesis: a conjunction of atoms. -/
abbrev Ctx := List Atom

def Ctx.Holds (c : Ctx) (r : Regs) : Prop := ∀ a ∈ c, a.holds r = true

/-- A class context: atoms shared by every form of an instruction class, so that consumers discharge
them once per class. -/
abbrev ClassCtx := Ctx

/-! ## Draws -/

/-- A draw at a labelled site: a Sail primitive draw, or one of the model's `undefined_T` generators
(the closed `ModelGen` enumeration). -/
inductive Undef : Type → Type 1 where
  | bits (n : Nat) : Undef (BitVec n)
  | bool : Undef Bool
  | int : Undef Int
  | nat : Undef Nat
  | range (lo hi : Int) : Undef Int
  | real {R : Type} [SailReal R] : Undef R
  | model (g : ModelGen) : Undef g.ty

noncomputable def Undef.run : {α : Type} → Undef α → ChoiceLabel → SailM α
  | _, .bits n, l => undefined_bitvector_at l n
  | _, .bool, l => undefined_bool_at l ()
  | _, .int, l => undefined_int_at l ()
  | _, .nat, l => undefined_nat_at l ()
  | _, .range lo hi, l => undefined_range_at l lo hi
  | _, @Undef.real R i, l => @undefined_real_at R i l ()
  | _, .model g, l => g.run l

/-- A draw is pure: it succeeds from any state and leaves the state unchanged. -/
def Undef.Pure {α : Type} (u : Undef α) : Prop :=
    ∀ (l : ChoiceLabel) (s : State), ∃ v, u.run l s = .ok v s

/-- The side condition under which a draw is pure: a `range` draw needs a non-empty range (the model
throws `Unreachable` otherwise); a model generator needs its purity fact. -/
def Undef.Safe : {α : Type} → Undef α → Prop
  | _, .range lo hi => lo ≤ hi
  | _, .model g => (Undef.model g).Pure
  | _, _ => True

/-! ## The fixed call vocabulary -/

/-- Exception entry: the model's exception-generating functions. -/
inductive Exc where
  | callSupervisor (imm : BitVec 16)
  | softwareBreakpoint (imm : BitVec 16)
  | spAlignmentFault
  | branchTargetException (va : BitVec 52)
  | undefinedFault
  | systemAccessTrap (el : BitVec 2) (ec : Int)
  | fpAccessTrap (el : BitVec 2)
  | takeException (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
  /-- (v2.4) `AArch64_CheckForSVCTrap imm`: the fine-grained and EL2 SVC trap check that runs before
  `CallSupervisor` (it may take a trap; otherwise it returns). -/
  | checkSupervisorTrap (imm : BitVec 16)
  /-- (v2.5) An alignment fault raised outside `Mem_read`/`Mem_set`
  (`AArch64_Abort va (AlignmentFault accdesc)`), as the exclusive-pair loads do. -/
  | alignmentAbort (va : BitVec 64) (accdesc : AccessDescriptor)

noncomputable def Exc.run : Exc → SailM Unit
  | .callSupervisor imm => AArch64_CallSupervisor imm
  | .softwareBreakpoint imm => AArch64_SoftwareBreakpoint imm
  | .spAlignmentFault => AArch64_SPAlignmentFault ()
  | .branchTargetException va => AArch64_BranchTargetException va
  | .undefinedFault => AArch64_UndefinedFault ()
  | .systemAccessTrap el ec => AArch64_SystemAccessTrap el ec
  | .fpAccessTrap el => AArch64_AdvSIMDFPAccessTrap el
  | .takeException el rec ret off => AArch64_TakeException el rec ret off
  | .checkSupervisorTrap imm => AArch64_CheckForSVCTrap imm
  | .alignmentAbort va accdesc => do
      let f ← AlignmentFault accdesc
      AArch64_Abort va f

/-- (v2.4) The system registers user code may access at EL0 with a keyed step interpretation. Other
selectors stay opaque (`SysOp.read`/`write`; keyed table in v2.5). -/
inductive UserSysReg where
  | tpidr_el0 | tpidrro_el0 | nzcv | fpcr | fpsr | dczid_el0
  deriving DecidableEq

/-- The packed selector `op0 ++ op1 ++ CRn ++ CRm ++ op2` (as in the register table and the L4 trap
keys). -/
def UserSysReg.key : UserSysReg → BitVec 16
  | .tpidr_el0 => 0xde82#16 | .tpidrro_el0 => 0xde83#16 | .nzcv => 0xda10#16
  | .fpcr => 0xda20#16 | .fpsr => 0xda21#16 | .dczid_el0 => 0xd807#16

def UserSysReg.op0 (r : UserSysReg) : BitVec 2 := r.key.extractLsb' 14 2
def UserSysReg.op1 (r : UserSysReg) : BitVec 3 := r.key.extractLsb' 11 3
def UserSysReg.crn (r : UserSysReg) : BitVec 4 := r.key.extractLsb' 7 4
def UserSysReg.crm (r : UserSysReg) : BitVec 4 := r.key.extractLsb' 3 4
def UserSysReg.op2 (r : UserSysReg) : BitVec 3 := r.key.extractLsb' 0 3

/-- The register location the selector names. -/
def UserSysReg.loc : UserSysReg → Loc
  | .tpidr_el0 => .bBitVec_64 .TPIDR_EL0 | .tpidrro_el0 => .bBitVec_64 .TPIDRRO_EL0 | .nzcv => .nzcv
  | .fpcr => .field .FPCR | .fpsr => .field .FPSR | .dczid_el0 => .bBitVec_64 .DCZID_EL0

/-- Writable at EL0 (TPIDRRO_EL0 and DCZID_EL0 are read-only there). -/
def UserSysReg.writable : UserSysReg → Bool
  | .tpidrro_el0 | .dczid_el0 => false
  | _ => true

/-- (v2.4) An MRS/MSR of a user system register: the decoder's access check
(`AArch64_CheckSystemAccess`, with `L` = 1 for a read and 0 for a write), then the execute body. -/
noncomputable def UserSysReg.access (r : UserSysReg) (t : BitVec 5) (read : Bool) : SailM Unit := do
  AArch64_CheckSystemAccess r.op0 r.op1 r.crn r.crm r.op2 t (if read then 1#1 else 0#1)
  execute_aarch64_instrs_system_register_system read r.crm.toNat r.crn.toNat r.op0.toNat r.op1.toNat
      r.op2.toNat
    t.toNat

/-- (v2.5) The direction of a keyed MRS / MSR. -/
inductive SysDir where
  | read | write
  deriving DecidableEq

/-- (v2.5b) A selector and direction user code may access at EL0: one of the six `UserSysReg`
selectors, written only if writable (ten directions). A keyed row carries this proof (`SysRow.el0`),
so a keyed call reaches only certified EL0 accesses at any exception level (l6-2). -/
def SysKeyEl0 (key : BitVec 16) (dir : SysDir) : Prop :=
  ∃ u : UserSysReg, u.key = key ∧ (dir = .read ∨ u.writable = true)

/-- (v2.5) One row of the keyed system-register table: a packed selector
`op0 ++ op1 ++ CRn ++ CRm ++ op2`, its direction, the value an MRS returns (`get`, reading only
`reads`) and the effect of an MSR (`put`, writing only `writes`), the precondition `pre` under which
the decoder's access check passes with no exception, and the draw sites the check advances when it
passes. The interpretation `SysRow.prog` and the per-row L1 statement `SysRow.Sound` are in
`Kit.SysTable`. -/
structure SysRow where
  key : BitVec 16
  dir : SysDir
  reads : List Loc
  writes : List Loc
  get : Regs → BitVec 64
  put : BitVec 64 → Regs → Regs
  get_reads : ∀ r r', Agree reads r r' → get r = get r'
  put_frames : ∀ v, Footprint.Frames writes (put v)
  pre : Regs → Bool
  sites : Regs → List Nat
  /-- (v2.5b) The selector is a certified EL0 access. -/
  el0 : SysKeyEl0 key dir

def SysRow.op0 (row : SysRow) : BitVec 2 := row.key.extractLsb' 14 2
def SysRow.op1 (row : SysRow) : BitVec 3 := row.key.extractLsb' 11 3
def SysRow.crn (row : SysRow) : BitVec 4 := row.key.extractLsb' 7 4
def SysRow.crm (row : SysRow) : BitVec 4 := row.key.extractLsb' 3 4
def SysRow.op2 (row : SysRow) : BitVec 3 := row.key.extractLsb' 0 3

/-- (v2.5) The model run of a keyed access: the decoder's access check (`L` = 1 for a read), then
the execute body (as `UserSysReg.access`). -/
noncomputable def SysRow.run (row : SysRow) (t : BitVec 5) : SailM Unit := do
  AArch64_CheckSystemAccess row.op0 row.op1 row.crn row.crm row.op2 t (if row.dir = .read then 1#1
      else 0#1)
  execute_aarch64_instrs_system_register_system (row.dir = .read) row.crm.toNat row.crn.toNat
      row.op0.toNat
    row.op1.toNat row.op2.toNat t.toNat

/-- System-register and system-instruction operations. Opaque: a form that reaches one has no step
content beyond the call until per-register L1 lemmas exist. -/
inductive SysOp where
  | accessCheck (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3)
      (rt : BitVec 5) (direction : BitVec 1)
  | writePState (field : PSTATEField) (operand : BitVec 4)
  | instr (op0 op1 crn crm op2 t : Int)
  | instrR (op0 op1 crn crm op2 t : Int)
  | instr128 (op0 op1 crn crm op2 t t2 : Int)
  | read (op0 op1 crn crm op2 t : Int)
  | write (op0 op1 crn crm op2 t : Int)
  | read128 (op0 op1 crn crm op2 t t2 : Int)
  | write128 (op0 op1 crn crm op2 t t2 : Int)

noncomputable def SysOp.run : SysOp → SailM Unit
  | .accessCheck op0 op1 crn crm op2 rt direction => AArch64_CheckSystemAccess op0 op1 crn crm op2
      rt direction
  | .writePState field operand => execute_aarch64_instrs_system_register_cpsr field operand
  | .instr a b c d e t => AArch64_SysInstr a b c d e t
  | .instrR a b c d e t => AArch64_SysInstrWithResult a b c d e t
  | .instr128 a b c d e t t2 => AArch64_SysInstr128 a b c d e t t2
  | .read a b c d e t => AArch64_SysRegRead a b c d e t
  | .write a b c d e t => AArch64_SysRegWrite a b c d e t
  | .read128 a b c d e t t2 => AArch64_SysRegRead128 a b c d e t t2
  | .write128 a b c d e t t2 => AArch64_SysRegWrite128 a b c d e t t2

/-- A timed wait receives the timeout read by the decoded instruction. -/
inductive TimedWait where
  | event (timeout : BitVec 64)
  | interrupt (timeout : BitVec 64)

/-- (v2.5b) System operations user code issues at EL0, each with its access check (split from
`SysOp`, whose privileged selector forms stay outside `v1Calls`; l6-2). -/
inductive UserSysOp where
  /-- (v2.4) MRS Xt, <user register> (access check, then read). -/
  | read (r : UserSysReg) (t : BitVec 5)
  /-- (v2.4) MSR <user register>, Xt (access check, then write). -/
  | write (r : UserSysReg) (t : BitVec 5)
  /-- (v2.5) A keyed MRS / MSR through a table row. -/
  | keyed (row : SysRow) (t : BitVec 5)
  /-- (v2.5b) DC ZVA, Xt: the non-keyed access check (`op0 = 1, op1 = 3, CRn = 7, CRm = 4, op2 = 1`;
  TME transactional failure), then the system operation (the EL0 / VHE / fine-grained traps in
  `DC_ZVA_SysOpsWrite`, then `AArch64_DataMemZero` of the `4 << DCZID_EL0.BS`-byte aligned block:
  one translation, then one zero byte store per byte in order). burn-3. -/
  | dcZva (t : BitVec 5)
  /-- (v2.5b) MSR <PSTATE field>, #imm (`op0 = 0, CRn = 4, Rt = 31`): the non-keyed access check,
  then the field write (`SMSTART` / `SMSTOP` for `op1 = 3, op2 = 3`, with `CheckSMEAccess`; SSBS,
  DIT, TCO, DAIFSet, DAIFClr, ...). `field` and `operand` are the decode's. burn-3. -/
  | msrImm (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (field : PSTATEField) (operand :
      BitVec 4)
  /-- (v2.5b) HINT system hints after decode (WFE, WFI, SEVL, ESB / vESB, CHKFEAT, ...). burn-1. -/
  | hint (op : SystemHintOp)
  | timedWait (wait : TimedWait)

noncomputable def UserSysOp.run : UserSysOp → SailM Unit
  | .read r t => r.access t true
  | .write r t => r.access t false
  | .keyed row t => row.run t
  | .dcZva t => do
      AArch64_CheckSystemAccess 1#2 3#3 7#4 4#4 1#3 t 0#1
      execute_aarch64_instrs_system_sysops false 4 7 1 3 1 t.toNat
  | .msrImm op1 crm op2 field operand => do
      AArch64_CheckSystemAccess 0#2 op1 4#4 crm op2 31#5 0#1
      execute_aarch64_instrs_system_register_cpsr field operand
  | .hint op => execute_aarch64_instrs_system_hints op
  | .timedWait (.event timeout) => Hint_WFE timeout.toNat .WFxType_WFET
  | .timedWait (.interrupt timeout) => Hint_WFI timeout.toNat .WFxType_WFIT

/-- (v2.3.1) Profiling-unit operations on a taken branch: Statistical Profiling (`SPEBranch`) and
the Branch Record Buffer (`BRBEBranch`). Opaque: their buffer updates are L1 facts of the profiling
class. -/
inductive ProfOp where
  | speBranch (target : BitVec 64) (bt : BranchType) (conditional taken : Bool)
  | brbeBranch (bt : BranchType) (conditional : Bool) (target : BitVec 64)
  /-- (v2.4) `SPESampleExtendedLoadStore ar excl at isLoad` (exclusives, ordered and atomic
  accesses). -/
  | speSampleExtendedLoadStore (ar excl at' : BitVec 1) (isLoad : Bool)
  /-- (v2.4) `SPESetDataVirtualAddress va`. -/
  | speSetDataVA (va : BitVec 64)
  /-- (v2.4) `PMUEvent ev`. -/
  | pmuEvent (ev : BitVec 16)
  | speOnIsb (pc : BitVec 64)

noncomputable def ProfOp.run : ProfOp → SailM Unit
  | .speBranch t bt c tk => SPEBranch t bt c tk
  | .brbeBranch bt c t => BRBEBranch bt c t
  | .speSampleExtendedLoadStore ar ex at' l => SPESampleExtendedLoadStore ar ex at' l
  | .speSetDataVA va => SPESetDataVirtualAddress va
  | .pmuEvent ev => PMUEvent ev
  | .speOnIsb pc => SPEBranch__1 (BitVec.addInt pc 4) .BranchType_DIR false false true

/-- (v2.4) The registers any cycle may change while debug and profiling are off: EDSCR (PipeAdv),
the PMU event accumulator, the last-branch flag and the SPE sample scratch state. One shared
footprint for the cycle factoring and the debug/profiling-off frames. -/
def CycleAmbient : List Loc :=
  [.bBitVec_32 ._EDSCR, .field .PMUEventAccumulator, .bBool .__last_branch_valid, .field
      .SPESampleOpType,
   .bBitVec_2 .SPESampleClass, .bBitVec_8 .SPESampleSubclass, .bBool .SPESampleSubclassValid,
   .bBitVec_64 .SPESampleEvents,
   -- (v2.4.1) SPESetDataVirtualAddress writes the sample address record and its valid bits
   -- unconditionally
   .bVector_BitVec_64_32 .SPESampleAddress, .bVector_Bool_32 .SPESampleAddressValid,
   -- (v2.4.2) SPEBranch clears the previous-branch valid flag on a taken branch with SPE disabled
   .bBool .SPESamplePreviousBranchAddressValid,
   -- (v2.5b) PMU counters, with the PMU enabled (Doug, 2026-12-04 23:16Z): PMUEvent's
   -- IncrementInstructionCounter
   -- writes the instruction counter and its overflow flags. EL0 cannot read them (L5
   -- PerfUserAccessOff); an overflow
   -- interrupt is an L4 irq visit.
   .bBitVec_64 .PMICNTR_EL0, .bBitVec_64 .PMOVSSET_EL0, .bBitVec_64 .PMOVSCLR_EL0,
   -- (v2.5c) the cycle hook (Doug, 2026-12-05): __CycleEnd -> AArch64_PMUCycle increments the cycle
   -- counter
   -- (AArch64_IncrementCycleCounter) and the event counters (AArch64_IncrementEventCounter); on an
   -- overflow
   -- ShouldBRBEFreeze -> BRBEFreeze sets BRBFCR_EL1.PAUSED and writes BRBTS_EL1. EL0 cannot read
   -- the counters
   -- under `PerfUserAccessOff` (they are in `PerfUserHidden`); BRBFCR_EL1 / BRBTS_EL1 are EL1
   -- registers, which an
   -- EL0 MRS cannot read (UNDEFINED or trapped).
   .bVector_BitVec_64_32 .PMEVCNTR_EL0, .bBitVec_64 .PMCCNTR_EL0, .bBitVec_64 .BRBFCR_EL1,
       .bBitVec_64 .BRBTS_EL1]

/-- (v2.5c) The PMU counter state in `CycleAmbient` that EL0 could read only with user access to the
performance monitors enabled: the instruction, cycle and event counters and the overflow flags.
`PerfUserAccessOff` hides them. -/
def PerfUserHidden : List Loc :=
  [.bBitVec_64 .PMICNTR_EL0, .bBitVec_64 .PMOVSSET_EL0, .bBitVec_64 .PMOVSCLR_EL0,
   .bVector_BitVec_64_32 .PMEVCNTR_EL0, .bBitVec_64 .PMCCNTR_EL0]

/-- (v2.5c) L5 premise (the deployment's kernel contract): EL0 access to the performance monitors is
disabled. `PMUSERENR_EL0` EN (bit 0), CR (bit 2), ER (bit 3), UEN (bit 4) and IR (bit 5) are clear,
so an EL0 read of any register in `PerfUserHidden` (MRS of PMCCNTR_EL0, PMEVCNTR<n>_EL0,
PMICNTR_EL0, PMOVSCLR_EL0 / PMOVSSET_EL0, or PMXEVCNTR_EL0) traps to EL1. SW (bit 1) only allows
software increments. Stock Linux leaves PMUSERENR_EL0 = 0 (`perf_user_access = 0`). This premise
justifies `PerfUserHidden` being in `CycleAmbient`. -/
def PerfUserAccessOff (s : State) : Prop :=
  Register.PMUSERENR_EL0.get s.regs &&& 0x3D#64 = 0#64

/-- (v2.5) A pointer-authentication key. The instruction selects it (A or B, instruction or data),
not a register. -/
inductive PacKey where
  | ia | ib | da | db
  deriving DecidableEq

/-- (v2.5) A pointer-authentication operation. `modifier` is the second operand exactly as the A64
pseudocode passes it (SP for the `*SP` forms, X16 for the `1716` forms, zero for the `Z` forms).
`combined` is the model's `is_combined`: true only for the combined authenticate-and-branch or -load
forms (RETAA/RETAB, BRAA, BLRAA, ERETAA, LDRAA/LDRAB). -/
inductive PacOp where
  | add (k : PacKey) (ptr modifier : BitVec 64)
  | auth (k : PacKey) (ptr modifier : BitVec 64) (combined : Bool)
  | addGeneric (x y : BitVec 64)
  | strip (ptr : BitVec 64) (data : Bool)
  deriving DecidableEq

/-- (v2.5) The model entry point of each operation. -/
noncomputable def PacOp.run : PacOp → SailM (BitVec 64)
  | .add .ia p m => AddPACIA p m
  | .add .ib p m => AddPACIB p m
  | .add .da p m => AddPACDA p m
  | .add .db p m => AddPACDB p m
  | .auth .ia p m c => AuthIA p m c
  | .auth .ib p m c => AuthIB p m c
  | .auth .da p m c => AuthDA p m c
  | .auth .db p m c => AuthDB p m c
  | .addGeneric x y => AddPACGA x y
  | .strip p d => Strip p d

/-- (v2.5) The declared-reads condition of a model query `run` under the register precondition
`pre`: from a state meeting `pre`, it succeeds and changes no registers, memory, tags or events; and
from two such states that differ only in registers agreeing on `reads`, it returns the same value
and leaves the same non-register state. -/
def DeclaredReads {α : Type} (run : SailM α) (reads : List Loc) (pre : Regs → Prop) : Prop :=
  (∀ s : State, pre s.regs → ∃ v s', run s = .ok v s' ∧ s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags
      = s.tags ∧
    s'.events = s.events) ∧
  (∀ (s : State) (r : Regs), pre s.regs → pre r → Agree reads s.regs r →
    ∀ v s', run s = .ok v s' → run { s with regs := r } = .ok v { s' with regs := r })

/-- (v2.5) A model query with declared reads (e.g. `BigEndian acctype`): a model function that only
reads registers and advances draw sites. `Prog.Reads` covers the call's arguments; the query's own
register reads are `reads`. -/
structure RegQuery (α : Type) where
  run : SailM α
  reads : List Loc
  pre : Regs → Prop
  declared : DeclaredReads run reads pre
  /-- (v2.5b) A query never writes registers, from any state and on every result (normal or error),
  with no precondition: `DeclaredReads` alone frames registers only under `pre` (found by l6-2). -/
  frame : ∀ s : State, (resultState (run s)).regs = s.regs

/-- Debug operations reached after the form's feature, legality and context checks. -/
inductive DebugOp where
  | changeState (target : BitVec 2)
  | haltInstruction

noncomputable def DebugOp.run : DebugOp → SailM Unit
  | .changeState target => DCPSInstruction target
  | .haltInstruction => Halt__1 DebugHalt_HaltInstruction false

/-- The fixed call vocabulary. -/
inductive Call : Type → Type 1 where
  | mem {α : Type} (c : Mem.Call α) : Call α
  | exc (e : Exc) : Call Unit
  | barrier (b : Barrier) : Call Unit
  | barrierExt (b : Barrier) : Call Unit
  | sys (op : SysOp) : Call Unit
  /-- (v2.5b) An EL0 system operation. -/
  | userSys (op : UserSysOp) : Call Unit
  | profile (op : ProfOp) : Call Unit
  | debug (op : DebugOp) : Call Unit
  /-- DSB transaction failure after the form tests TME and positive transaction depth. -/
  | failDsbTransaction : Call Unit
  /-- (v2.5) Pointer authentication; the result is the computed pointer or code. -/
  | pac (op : PacOp) : Call (BitVec 64)
  /-- (v2.5) A model query with declared reads. -/
  | query {α : Type} (q : RegQuery α) : Call α
  /-- (v2.5) A reachable model-internal error, named (`ModelDefect`). -/
  | defect (d : ModelDefect) : Call Unit

noncomputable def Call.run : {α : Type} → Call α → SailM α
  | _, .mem c => c.run
  | _, .exc e => e.run
  | _, .barrier b => PreSail.sail_barrier b
  | _, .barrierExt b => PreSail.sail_barrier_ext b
  | _, .sys op => op.run
  | _, .userSys op => op.run
  | _, .profile op => op.run
  | _, .debug op => op.run
  | _, .failDsbTransaction => FailTransaction .TMFailure_ERR false
  | _, .pac op => op.run
  | _, .query q => q.run
  | _, .defect d => d.run

inductive CallClass where
  | memory | exceptionEntry | event | opaqueSys | profiling
  | debug | transaction
  /-- (v2.5) The model operation carries the behaviour; its asserts are covered by census atoms
  (`res0Walk`, `pacTxSZ`). -/
  | pointerAuth
  /-- (v2.5) Its L1 fact is the query's own `DeclaredReads` proof. -/
  | query
  /-- (v2.5) A model defect: the run ends in a model-internal error (`L1Status.finding`). -/
  | modelDefect
  /-- (v2.5b) An EL0 system operation; L1 by kind (keyed rows: `Kit.SysTable`). -/
  | userSys
  deriving DecidableEq

def Call.cls : {α : Type} → Call α → CallClass
  | _, .mem _ => .memory
  | _, .exc _ => .exceptionEntry
  | _, .barrier _ => .event
  | _, .barrierExt _ => .event
  | _, .sys _ => .opaqueSys
  | _, .userSys _ => .userSys
  | _, .profile _ => .profiling
  | _, .debug _ => .debug
  | _, .failDsbTransaction => .transaction
  | _, .pac _ => .pointerAuth
  | _, .query _ => .query
  | _, .defect _ => .modelDefect

def Mem.Call.kind : {α : Type} → Mem.Call α → CallKind
  | _, .read .. => .read
  | _, .readP .. => .readP
  | _, .write .. => .write
  | _, .writeP .. => .writeP
  | _, .writePO .. => .writePO
  | _, .atomic .. => .atomic
  | _, .atomicRCW .. => .atomicRCW
  | _, .tagRead .. => .tagRead
  | _, .tagWrite .. => .tagWrite
  | _, .load64B .. => .load64B
  | _, .store64B .. => .store64B
  | _, .store64BRet .. => .store64BRet
  | _, .setExclusive .. => .setExclusive
  | _, .exclusivePass .. => .exclusivePass
  | _, .gcsPush .. => .gcsPush
  | _, .gcsPop .. => .gcsPop

def Exc.kind : Exc → CallKind
  | .callSupervisor _ => .callSupervisor
  | .softwareBreakpoint _ => .softwareBreakpoint
  | .spAlignmentFault => .spAlignmentFault
  | .branchTargetException _ => .branchTargetException
  | .undefinedFault => .undefinedFault
  | .systemAccessTrap .. => .systemAccessTrap
  | .fpAccessTrap _ => .fpAccessTrap
  | .takeException .. => .takeException
  | .checkSupervisorTrap _ => .checkSupervisorTrap
  | .alignmentAbort .. => .alignmentAbort

def Call.kind : {α : Type} → Call α → CallKind
  | _, .mem c => c.kind
  | _, .exc e => e.kind
  | _, .barrier _ => .barrier
  | _, .barrierExt _ => .barrierExt
  | _, .sys (.instr128 ..) => .sysInstr128
  | _, .sys _ => .sys
  | _, .userSys (.timedWait _) => .timedWait
  | _, .userSys _ => .userSys
  | _, .profile _ => .profile
  | _, .debug _ => .debug
  | _, .failDsbTransaction => .failDsbTransaction
  | _, .pac _ => .pac
  | _, .query _ => .query
  | _, .defect d => .defect d

def CallKind.cls : CallKind → CallClass
  | .callSupervisor | .softwareBreakpoint | .spAlignmentFault | .branchTargetException |
      .undefinedFault
  | .systemAccessTrap | .fpAccessTrap | .takeException | .checkSupervisorTrap | .alignmentAbort =>
      .exceptionEntry
  | .barrier | .barrierExt => .event
  | .sys | .sysInstr128 => .opaqueSys
  | .userSys | .timedWait => .userSys
  | .profile => .profiling
  | .debug => .debug
  | .failDsbTransaction => .transaction
  | .pac => .pointerAuth
  | .query => .query
  | .defect _ => .modelDefect
  | _ => .memory

/-- (v2.3.1b) Every call of kind `k` changes registers only within `ws`: on every result (normal or
exception), every location that overlaps nothing in `ws` keeps its value. `Prog.Writes` covers
`setRegs` footprints only; a call's register effect is covered by a `CallFootprint` for its kind,
and a form whose calls lack one is not liftable. -/
def CallFrames (k : CallKind) (ws : List Loc) : Prop :=
  ∀ {α : Type} (c : Call α), c.kind = k → ∀ (s : State) (l : Loc), (∀ w ∈ ws, w.overlaps l = false)
      →
    Agree [l] s.regs (resultState ((c.run : SailM α) s)).regs

/-- (v2.3.1b) A proved register footprint for a call kind (an L1 frame fact). -/
structure CallFootprint (k : CallKind) where
  ws : List Loc
  frames : CallFrames k ws

/-- Status of a call class's L1 outcome facts. `proved` carries the fact and its proof. -/
inductive L1Status where
  | proved (fact : Prop) (pf : fact)
  /-- Planned, not yet proved: paths through the call are not classified. -/
  | pending
  /-- The call carries the whole behaviour; no step content. -/
  | noContent
  /-- (v2.5) The call is a named model defect: every run ends in a model-internal error
  (`modelDefect_error`), a census FINDING. -/
  | finding

/-- Event calls only append to the event log: registers, memory, tags and choice state are
unchanged. -/
def EventCallsOnlyLog : Prop :=
  ∀ (c : Call Unit) (s : State), c.cls = .event →
    ∃ s', c.run s = .ok () s' ∧ s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags ∧
      s'.choiceState = s.choiceState ∧ s'.choiceOcc = s.choiceOcc

/-! ## Effect programs -/

/-- An effect program. `setRegs` updates registers within a canonical footprint. `bump` advances a
draw site whose value is unused. `choose` draws with a model generator. `test` branches on a pure
condition. `call` runs a fixed-vocabulary call. `raise` throws an architectural exception. -/
inductive Prog : Type 1 where
  | done
  | setRegs (g : State → Regs → Regs) (fp : Footprint) (k : Prog)
  | bump (site : Nat) (k : Prog)
  /-- (v2.3.1) Advances the draw sites `ks r`, computed from the registers, in order; their values
  are unused. -/
  | skip (ks : Regs → List Nat) (k : Prog)
  /-- (v2.3.1) Reads a value from the registers now, for use later in the program (e.g. a store's
  data, read before an earlier memory call). -/
  | peek {α : Type} (f : Regs → α) (k : α → Prog)
  | choose {α : Type} (site : Nat) (u : Undef α) (k : α → Prog)
  | test (c : State → Bool) (t e : Prog)
  | call {α : Type} (c : State → Call α) (k : α → Prog)
  | raise (e : State → exception)

/-- Advance the draw sites `ks`, in order. -/
noncomputable def skipSites : List Nat → SailM Unit
  | [] => pure ()
  | k :: ks => do
      let _ ← PreSail.occLabel k
      skipSites ks

noncomputable def Prog.run : Prog → SailM Unit
  | .done => pure ()
  | .setRegs g _ k => do
      let s ← get
      set { s with regs := g s s.regs }
      k.run
  | .bump site k => do
      let _ ← PreSail.occLabel site
      k.run
  | .skip ks k => do
      let s ← get
      skipSites (ks s.regs)
      k.run
  | .peek f k => do
      let s ← get
      (k (f s.regs)).run
  | .choose site u k => do
      let l ← PreSail.occLabel site
      let v ← u.run l
      (k v).run
  | .test c t e => do
      let s ← get
      if c s then t.run else e.run
  | .call c k => do
      let s ← get
      let v ← (c s).run
      (k v).run
  | .raise e => do
      let s ← get
      throw (Sail.Error.User (e s))

/-- Every function in the program reads only the locations `ls` of the register file. For a register
update this means: its values on its footprint depend only on `ls` (outside the footprint it is the
identity, by `Prog.FramesOK`). -/
inductive Prog.Reads (ls : List Loc) : Prog → Prop where
  | done : Prog.Reads ls .done
  | setRegs {g fp k} :
      (∀ (s s' : State) (r r' : Regs), Agree ls s.regs s'.regs → Agree ls r r' → Agree fp (g s r) (g
          s' r')) →
      Prog.Reads ls k → Prog.Reads ls (.setRegs g fp k)
  | bump {site k} : Prog.Reads ls k → Prog.Reads ls (.bump site k)
  | skip {ks k} : (∀ r r' : Regs, Agree ls r r' → ks r = ks r') → Prog.Reads ls k → Prog.Reads ls
      (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ r r' : Regs, Agree ls r r' → f r = f r') → (∀ v, Prog.Reads ls
      (k v)) →
      Prog.Reads ls (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, Prog.Reads ls (k v)) → Prog.Reads ls (.choose site u
      k)
  | test {c t e} : (∀ s s' : State, Agree ls s.regs s'.regs → c s = c s') → Prog.Reads ls t →
      Prog.Reads ls e →
      Prog.Reads ls (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ s s' : State, Agree ls s.regs s'.regs → c s = c s') →
      (∀ v, Prog.Reads ls (k v)) → Prog.Reads ls (.call c k)
  | raise {e} : (∀ s s' : State, Agree ls s.regs s'.regs → e s = e s') → Prog.Reads ls (.raise e)

/-- (v2.3.1) Every register update in the program stays within the locations `ws` (each `setRegs`
footprint is contained in `ws`). Calls are classified separately (`Prog.Calls`). -/
inductive Prog.Writes (ws : List Loc) : Prog → Prop where
  | done : Prog.Writes ws .done
  | setRegs {g fp k} : (∀ l ∈ fp, l ∈ ws) → Prog.Writes ws k → Prog.Writes ws (.setRegs g fp
      k)
  | bump {site k} : Prog.Writes ws k → Prog.Writes ws (.bump site k)
  | skip {ks k} : Prog.Writes ws k → Prog.Writes ws (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Prog.Writes ws (k v)) → Prog.Writes ws (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, Prog.Writes ws (k v)) → Prog.Writes ws (.choose site u
      k)
  | test {c t e} : Prog.Writes ws t → Prog.Writes ws e → Prog.Writes ws (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ v, Prog.Writes ws (k v)) → Prog.Writes ws (.call c k)
  | raise {e} : Prog.Writes ws (.raise e)

/-- (v2.3.1) Every call in the program has one of the kinds `cs`. -/
inductive Prog.Calls (cs : List CallKind) : Prog → Prop where
  | done : Prog.Calls cs .done
  | setRegs {g fp k} : Prog.Calls cs k → Prog.Calls cs (.setRegs g fp k)
  | bump {site k} : Prog.Calls cs k → Prog.Calls cs (.bump site k)
  | skip {ks k} : Prog.Calls cs k → Prog.Calls cs (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Prog.Calls cs (k v)) → Prog.Calls cs (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, Prog.Calls cs (k v)) → Prog.Calls cs (.choose site u
      k)
  | test {c t e} : Prog.Calls cs t → Prog.Calls cs e → Prog.Calls cs (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ s, (c s).kind ∈ cs) → (∀ v, Prog.Calls cs (k v)) →
      Prog.Calls cs (.call c k)
  | raise {e} : Prog.Calls cs (.raise e)

/-- (v2.3.1b) Every value-relevant draw (`choose`) of the program is at a site in `ks`.
(`bump`/`skip` advance sites whose values are unused.) -/
inductive Prog.ChoiceSites (ks : List Nat) : Prog → Prop where
  | done : Prog.ChoiceSites ks .done
  | setRegs {g fp k} : Prog.ChoiceSites ks k → Prog.ChoiceSites ks (.setRegs g fp k)
  | bump {site k} : Prog.ChoiceSites ks k → Prog.ChoiceSites ks (.bump site k)
  | skip {sites k} : Prog.ChoiceSites ks k → Prog.ChoiceSites ks (.skip sites k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Prog.ChoiceSites ks (k v)) → Prog.ChoiceSites ks (.peek f k)
  | choose {α site} {u : Undef α} {k} : site ∈ ks → (∀ v, Prog.ChoiceSites ks (k v)) →
      Prog.ChoiceSites ks (.choose site u k)
  | test {c t e} : Prog.ChoiceSites ks t → Prog.ChoiceSites ks e → Prog.ChoiceSites ks (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ v, Prog.ChoiceSites ks (k v)) → Prog.ChoiceSites ks
      (.call c k)
  | raise {e} : Prog.ChoiceSites ks (.raise e)

/-- (v2.3.1b) The program has no `raise` node (it may still make exception calls, which `Prog.Calls`
records). -/
inductive Prog.NoRaise : Prog → Prop where
  | done : Prog.NoRaise .done
  | setRegs {g fp k} : Prog.NoRaise k → Prog.NoRaise (.setRegs g fp k)
  | bump {site k} : Prog.NoRaise k → Prog.NoRaise (.bump site k)
  | skip {sites k} : Prog.NoRaise k → Prog.NoRaise (.skip sites k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Prog.NoRaise (k v)) → Prog.NoRaise (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, Prog.NoRaise (k v)) → Prog.NoRaise (.choose site u k)
  | test {c t e} : Prog.NoRaise t → Prog.NoRaise e → Prog.NoRaise (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ v, Prog.NoRaise (k v)) → Prog.NoRaise (.call c k)

/-- (v2.5) Every `raise` of the program throws an exception whose kind is in `ks`. -/
inductive Prog.Raises (ks : List RaiseKind) : Prog → Prop where
  | done : Prog.Raises ks .done
  | setRegs {g fp k} : Prog.Raises ks k → Prog.Raises ks (.setRegs g fp k)
  | bump {site k} : Prog.Raises ks k → Prog.Raises ks (.bump site k)
  | skip {sites k} : Prog.Raises ks k → Prog.Raises ks (.skip sites k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Prog.Raises ks (k v)) → Prog.Raises ks (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, Prog.Raises ks (k v)) → Prog.Raises ks (.choose site u
      k)
  | test {c t e} : Prog.Raises ks t → Prog.Raises ks e → Prog.Raises ks (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ v, Prog.Raises ks (k v)) → Prog.Raises ks (.call c k)
  | raise {e} : (∀ s, RaiseKind.of (e s) ∈ ks) → Prog.Raises ks (.raise e)

/-- The outcome of a run. Model-internal errors are not an outcome. -/
inductive Outcome where
  | normal | exception
  deriving DecidableEq

def Outcome.of {α : Type} : EStateM.Result (Sail.Error ArmFull.exception) State α → Option Outcome
  | .ok _ _ => some .normal
  | .error (.User _) _ => some .exception
  | .error _ _ => none

/-- No run of `p` ends in a model-internal error. -/
def Prog.NoModelError (p : Prog) : Prop := ∀ s, (Outcome.of (p.run s)).isSome

/-- Per-path side conditions: every draw on the program is `Safe`, and every call on it ends without
a model-internal error at the state where it is made. `Prog.noModelError_of_safe` (kit) proves
`p.Safe → p.NoModelError`. -/
inductive Prog.Safe : Prog → Prop where
  | done : Prog.Safe .done
  | setRegs {g fp k} : Prog.Safe k → Prog.Safe (.setRegs g fp k)
  | bump {site k} : Prog.Safe k → Prog.Safe (.bump site k)
  | skip {ks k} : Prog.Safe k → Prog.Safe (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Prog.Safe (k v)) → Prog.Safe (.peek f k)
  | choose {α site} {u : Undef α} {k} : u.Safe → (∀ v, Prog.Safe (k v)) → Prog.Safe (.choose site u
      k)
  | test {c t e} : Prog.Safe t → Prog.Safe e → Prog.Safe (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ s, (Outcome.of ((c s).run s)).isSome) → (∀ v, Prog.Safe
      (k v)) →
      Prog.Safe (.call c k)
  | raise {e} : Prog.Safe (.raise e)

/-- (D623 e) Every register update restores its footprint: for each `setRegs g fp`, restoring `fp`
from `g s` gives back the whole register file (`Footprint.Frames`). Formerly the `frames` field of
`setRegs`; a separate fact, so `Prog` is data only. -/
inductive Prog.FramesOK : Prog → Prop where
  | done : Prog.FramesOK .done
  | setRegs {g fp k} : (∀ s, fp.Frames (g s)) → Prog.FramesOK k → Prog.FramesOK (.setRegs g fp k)
  | bump {site k} : Prog.FramesOK k → Prog.FramesOK (.bump site k)
  | skip {ks k} : Prog.FramesOK k → Prog.FramesOK (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Prog.FramesOK (k v)) → Prog.FramesOK (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, Prog.FramesOK (k v)) →
      Prog.FramesOK (.choose site u k)
  | test {c t e} : Prog.FramesOK t → Prog.FramesOK e → Prog.FramesOK (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ v, Prog.FramesOK (k v)) → Prog.FramesOK (.call c k)
  | raise {e} : Prog.FramesOK (.raise e)

/-! ## Premises above L1

Model-error census findings (v2.4) that are reachable on legal states and are not step outcomes. A
statement that needs one names it; L1 step theorems never assume them. -/

/-- (v2.4) A premise owned above L1. -/
inductive AboveL1Premise where
  /-- The memory interface returns no synchronous external abort (OS/platform, L4). On such an abort
  the model can fail an assertion on an UNKNOWN draw (`AArch64_PEErrorState` asserts
  `!FaultIsCorrected()`), and the RAS syndrome encoders assert features. Census sites:
  HandleExternalAbort, AArch64_PEErrorState, AArch64_SyncExternalAbortTarget (2),
  AArch64_EncodeSyncErrorSyndrome, AArch64_EncodeAsyncErrorSyndrome, EncodeLDFSC (2), PFAR_set. -/
  | noSyncExternalAbort
  /-- User-reachable physical addresses exclude the GIC window (L2 memory map, L4). `gic_read_ram`
  fails outside its RAM (2 census sites). -/
  | gicWindowUnmapped
  deriving DecidableEq

/-! ## Form specifications -/

/-- One case of a form: a context hypothesis and, for each carrier and encoding, an effect program.
-/
structure Case (Fields : Type) where
  ctx : Ctx
  prog : (real : Type) → [SailReal real] → Fields → Prog

/-- (v2.4) A case whose program is defined for lawful real carriers (`SailReal.Laws`) only, such as
a floating-point program that uses a rounding function whose termination rests on the laws. On a
lawless carrier the program is `fallback`; a form built from such cases sets `FormSpec.lawful` and
proves `StepTheoremLawful`, where the program is `progL` (`Case.ofLawful_prog`). -/
noncomputable def Case.ofLawful {Fields : Type} (ctx : Ctx)
    (progL : (real : Type) → [SailReal real] → [SailReal.Laws real] → Fields → Prog) (fallback :
        Prog) :
    Case Fields where
  ctx := ctx
  prog :=
      fun real _ x => open Classical in if h : SailReal.Laws real then @progL real _ h x else
          fallback

/-- A specification of inventory form `form`. Its encoding pattern, decode clause index, retry floor
and reserved cubes are definitional (`Form.mask`, `Form.value`, `Form.seeIndex`, `Form.seeFloor`,
`Form.reserved`, all generated from the model's decoder clauses); the specification supplies the
fields, the encoder and the cases. -/
structure FormSpec (form : Form) where
  Fields : Type
  encode : Fields → BitVec 32
  encode_mask : ∀ x, encode x &&& form.mask = form.value
  encode_inj : Function.Injective encode
  /-- Every word of the form's pattern outside the reserved cubes is an encoding. -/
  encode_onto : ∀ w, w &&& form.mask = form.value → (∀ c ∈ form.reserved, w &&& c.1 ≠ c.2) →
    ∃ x, encode x = w
  cases : List (Case Fields)
  /-- Every case's context is satisfiable together with user-readiness. -/
  sat : ∀ c ∈ cases, ∃ s : State, UserReady form s ∧ c.ctx.Holds s.regs
  /-- The cases cover every user-ready state. -/
  covers : ∀ s : State, UserReady form s → ∃ c ∈ cases, c.ctx.Holds s.regs
  /-- The register locations the programs may read. -/
  reads : List Loc
  reads_ok : ∀ c ∈ cases, ∀ (real : Type) [SailReal real] (x : Fields), (c.prog real x).Reads reads
  /-- (v2.4) The step theorem assumes a lawful real carrier (`SailReal.Laws`). The frozen model is
  carrier-parametric: `SailReal` has operations only, and with a lawless carrier the floating-point
  rounding loops of the model can exhaust their fuel. Floating-point forms set this flag and prove
  their step theorem for every lawful carrier (`StepTheoremLawful`); the `Rat` instance shows the
  hypothesis is satisfiable. Every other form keeps the default and proves `StepTheorem` for every
  carrier. -/
  lawful : Bool := false
  /-- (v2.4) Only a floating-point form may assume a lawful carrier. -/
  lawful_fp : lawful = true → form.isFP = true

/-- (v2.3.1b) The effects of a specification's programs: the `setRegs` footprints (`writes`), the
call kinds (`calls`; their register effects are covered by `CallFootprint` facts), the
value-relevant draw sites (`choices`), and whether a program may `raise`. A companion of `FormSpec`;
with `reads` it decides whether a form's effect stays within a view. -/
structure FormEffects {form : Form} (S : FormSpec form) where
  writes : List Loc
  writes_ok : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields), (c.prog real x).Writes
      writes
  calls : List CallKind
  calls_ok : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields), (c.prog real x).Calls
      calls
  choices : List Nat
  choices_ok : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields), (c.prog real
      x).ChoiceSites choices
  raises : Bool
  raises_ok : raises = false → ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields),
      (c.prog real x).NoRaise
  /-- (v2.5) The kinds of exception the programs may raise (default: every kind, no claim). -/
  raiseKinds : List RaiseKind := RaiseKind.all
  raiseKinds_ok : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields), (c.prog real
      x).Raises raiseKinds
  /-- (v2.5) Choice sites whose drawn value cannot change the user view (default: none). The
  obligation against `UserView` is stated with the liftability check, which imports this module. -/
  invisible : List Nat := []
  invisible_sub : ∀ i ∈ invisible, i ∈ choices

/-- The per-form step theorem. -/
def StepTheorem {form : Form} (f : FormSpec form) : Prop :=
  ∀ c ∈ f.cases, ∀ (real : Type) [SailReal real] (x : f.Fields) (pc : Int) (s : State),
    UserReady form s → c.ctx.Holds s.regs →
      (__DecodeA64 (real := real) pc (f.encode x) : SailM Unit) s = (c.prog real x).run s

/-- (v2.4) The step theorem of a form with a lawful real carrier: as `StepTheorem`, for every
carrier with `SailReal.Laws`. -/
def StepTheoremLawful {form : Form} (f : FormSpec form) : Prop :=
  ∀ c ∈ f.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : f.Fields) (pc : Int) (s :
      State),
    UserReady form s → c.ctx.Holds s.regs →
      (__DecodeA64 (real := real) pc (f.encode x) : SailM Unit) s = (c.prog real x).run s

/-- (v2.4) The step theorem a specification owes: `StepTheorem`, or `StepTheoremLawful` when it sets
`lawful`. -/
def FormSpec.Step {form : Form} (f : FormSpec form) : Prop :=
  if f.lawful then StepTheoremLawful f else StepTheorem f

/-- (v2.3.1b) One form's bundle for the gate: its specification, step theorem and effects. -/
structure FormWitness (form : Form) where
  spec : FormSpec form
  step : spec.Step
  effects : FormEffects spec

end IsaWitness.Std
