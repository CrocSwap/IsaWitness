/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Step.UserView.ReleaseProjection
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.FormClass`: Per-form dependence classification for
    `UserCycleLeakDetermined`

Family-agnostic, generated classification of every admitted EL0 instruction form from its
kernel-checked L1 `FormWitness` (`FormSpec` + `FormEffects`) and Sail's `UserContentRegsEq`
(`IsaWitness.Std.Leak.userContentOf`).

Format coordinated with `burn-5` (cycle owner, `8b22`):
* `addrDeps : List Loc` — locations whose values feed effective addresses
    (and thus walks / cache sets).
* `ctrlDeps : List Loc` — locations that feed next PC or fault/exception decisions;
    `hasDataDepNonContentControl`
  is derived directly from `ctrlDeps`.
* `intrinsicNonContentWrites`, `speProfileWrites`, `branchControlWrites`, `hasSysRegWrite`,
  `eventShape`, `isCacheMaintOperandForm` (feeds `gap.c6-maint`).
* `FormClassSound` & `pureOrEntryGuard_formClassSound` — kernel-checked soundness theorems linking
  the classification directly to `cycleLeak`, discharging all 130 `pureEntryGuardOnly` forms
  (every pure integer ALU, pure SIMD/FP, and `bti` form) automatically.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-! ## 1. Register location classification (matching `userContentOf`) -/

/-- Decidable check whether `l : Loc` is inside `userContentOf` (EL0 user-content registers:
GPRs, SP_EL0, NZCV, PSTATE.{DIT,TCO,SSBS}, Z/V/P/ZA/FFR/ZT0, FPSR, FPCR, TPIDR_EL0, TPIDR2_EL0).
Note: `SPSR_EL1`/`SPSR_EL2` are partially masked by `userPstateMask` in `userContentOf`, so a full
write to `SPSR_EL1`/`SPSR_EL2` is conservatively classified as non-user-content (`false`). -/
def isUserContentLoc : Loc → Bool
  | .gpr _ => true
  | .nzcv => true
  | .pstate .DIT => true
  | .pstate .TCO => true
  | .pstate .SSBS => true
  | .z _ => true
  | .vlow _ => true
  | .p _ => true
  | .field .SP_EL0 => true
  | .field .«_ZT0» => true
  | .field .«_ZA» => true
  | .field .«_FFR» => true
  | .field .FPSR => true
  | .field .FPCR => true
  | .bBitVec_64 .TPIDR_EL0 => true
  | .bBitVec_64 .TPIDR2_EL0 => true
  | _ => false

/-- Shared decode-wrapper / exception-entry boilerplate locations that appear in L1
    `FormEffects.writes`
because of the `EndOfDecode` BTI/FP-trap/SEE envelope rather than intrinsic normal-path writes. -/
def isEntryTrapBoilerplateLoc : Loc → Bool
  | .field .«_PC» => true
  | .pstate .EL => true
  | .bBitVec_64 .TPIDRRO_EL0 => true
  | .bBitVec_64 .ELR_EL1 => true
  | .bBitVec_64 .ELR_EL2 => true
  | .bBitVec_64 .ELR_EL3 => true
  | .bBitVec_64 .SPSR_EL1 => true
  | .bBitVec_64 .SPSR_EL2 => true
  | .bBitVec_64 .SPSR_EL3 => true
  | .bInt .SEE => true
  | _ => false

/-- Statistical Profiling Extension (SPE) scratch registers written by conditional/compare/SIMD
    forms. -/
def isSpeProfileLoc : Loc → Bool
  | .bBitVec_64 .SPESampleEvents => true
  | .bBitVec_8 .SPESampleSubclass => true
  | .bBitVec_2 .SPESampleClass => true
  | .bBool .SPESampleSubclassValid => true
  | .field .SPESampleOpType => true
  | _ => false

/-- Intrinsic branch/BTI/GCS control-flow register locations. -/
def isBranchControlLoc : Loc → Bool
  | .field .Branchtypetaken => true
  | .field .«__BranchTaken» => true
  | .field .BTypeCompatible => true
  | .field .BTypeNext => true
  | .pstate .BTYPE => true
  | .bBitVec_64 .GCSPR_EL0 => true
  | .field .ShouldAdvanceSS => true
  | .field .ShouldAdvanceIT => true
  | _ => false

/-- Intrinsic system-register locations outside user content, entry-trap boilerplate, SPE scratch,
and branch/BTI/GCS control. -/
def isIntrinsicSysRegLoc (l : Loc) : Bool :=
  !isUserContentLoc l && !isEntryTrapBoilerplateLoc l && !isSpeProfileLoc l && !isBranchControlLoc l

/-- All 31 architectural general-purpose register locations `X0..X30` (used as conservative
operand dependence for opaque `.sys` cache-maintenance forms such as `SYS`/`DC`/`IC`). -/
def allGprLocs : List Loc :=
  (List.finRange 31).map .gpr

/-! ## 2. Call-kind & erased-event shape classification -/

/-- Entry-guard trap calls emitted by the `EndOfDecode` wrapper (BTI check, FP-access check,
generic exception entry). Every such call always unwinds via `AArch64_TakeException` and never
returns `.ok`. -/
def isEntryGuardCall : CallKind → Bool
  | .branchTargetException | .fpAccessTrap | .takeException => true
  | _ => false

/-- Explicit data-memory call kinds (governed by `dataVATrace` + `WalkLeakDetermined`). -/
def isExplicitMemCall : CallKind → Bool
  | .read | .readP | .write | .writeP | .writePO | .atomic | .atomicRCW
  | .tagRead | .tagWrite | .load64B | .store64B | .store64BRet
  | .setExclusive | .exclusivePass => true
  | _ => false

/-- Guarded Control Stack (GCS) shadow-stack call kinds (`BL`, `BLR`, `RET`). -/
def isGcsCall : CallKind → Bool
  | .gcsPush | .gcsPop => true
  | _ => false

/-- Barrier call kinds (`DMB`). -/
def isBarrierCall : CallKind → Bool
  | .barrier | .barrierExt => true
  | _ => false

/-- Explicit trap/exception call kinds outside the shared entry-guard envelope. -/
def isExplicitTrapCall : CallKind → Bool
  | .callSupervisor | .softwareBreakpoint | .spAlignmentFault | .undefinedFault
  | .systemAccessTrap | .checkSupervisorTrap | .alignmentAbort => true
  | _ => false

/-- Erased-event shape of an admitted EL0 form, derived from `FormEffects.calls` and `raises`. -/
inductive EventShape where
  | pureNoEvents
  | pureEntryGuardOnly
  | branchControl
  | explicitDataMem
  | barrier
  | userSysOrHint
  | sysRegOrMaint
  | trapOnly
  | mixed
  deriving DecidableEq, Repr

def EventShape.label : EventShape → String
  | .pureNoEvents => "pureNoEvents"
  | .pureEntryGuardOnly => "pureEntryGuardOnly"
  | .branchControl => "branchControl"
  | .explicitDataMem => "explicitDataMem"
  | .barrier => "barrier"
  | .userSysOrHint => "userSysOrHint"
  | .sysRegOrMaint => "sysRegOrMaint"
  | .trapOnly => "trapOnly"
  | .mixed => "mixed"

/-- Helper for forms that have at least one call outside `isEntryGuardCall`. -/
def classifyNonGuard (hasMem hasBranch hasBar hasUserSys hasSys hasTrap : Bool) : EventShape :=
  let majorCount :=
    (if hasMem then 1 else 0) +
    (if hasBranch && !hasMem then 1 else 0) +
    (if hasBar then 1 else 0) +
    (if hasUserSys then 1 else 0) +
    (if hasSys then 1 else 0)
  if majorCount > 1 then .mixed
  else if hasMem then .explicitDataMem
  else if hasBranch then .branchControl
  else if hasUserSys then .userSysOrHint
  else if hasSys then .sysRegOrMaint
  else if hasBar then .barrier
  else if hasTrap then .trapOnly
  else .mixed

private theorem classifyNonGuard_ne_pure (a b c d e f : Bool) :
    classifyNonGuard a b c d e f ≠ .pureNoEvents ∧
    classifyNonGuard a b c d e f ≠ .pureEntryGuardOnly := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- Classify erased-event shape from `calls` and `raises`. -/
def classifyEventShape (calls : List CallKind) (raises : Bool) : EventShape :=
  if calls.isEmpty && !raises then
    .pureNoEvents
  else if calls.all isEntryGuardCall then
    .pureEntryGuardOnly
  else
    classifyNonGuard
      (calls.any isExplicitMemCall)
      (calls.any (fun c => c == .profile || isGcsCall c))
      (calls.any isBarrierCall)
      (calls.any (fun c => c == .userSys || c == .pac))
      (calls.any (· == .sys))
      (calls.any isExplicitTrapCall)

/-- Check whether `form` is a cache-maintenance operand form (AArch64 `SYS`, which carries
EL0 `DC`/`IC` cache-maintenance ops with a register-held VA operand feeding `gap.c6-maint`). -/
def isCacheMaintForm : Form → Bool
  | .«sys_aarch64_instrs_system_sysops» => true
  | _ => false

/-- Check whether `form` is `MRS` (system-register read, not a system-register write). -/
def isSysRegReadOnlyForm : Form → Bool
  | .«mrs_aarch64_instrs_system_register_system» => true
  | _ => false

/-! ## 3. Per-form dependence classification record -/

/-- Generated dependence-classification row for one admitted EL0 form, consumable by the
paired-cycle proof (`UserCycleLeakDetermined`) and audit tables. -/
structure FormClassRow where
  form : Form
  readsUserContent : Bool
  /-- Locations whose values may feed effective addresses (walks and cache sets). -/
  addrDeps : List Loc
  /-- Locations whose values may feed next PC or fault/exception decisions. -/
  ctrlDeps : List Loc
  /-- All non-user-content locations in `FormEffects.writes` (including entry-trap boilerplate). -/
  nonContentWrites : List Loc
  /-- Non-user-content writes excluding the shared `EndOfDecode` entry-trap boilerplate. -/
  intrinsicNonContentWrites : List Loc
  /-- SPE statistical-profiling scratch writes. -/
  speProfileWrites : List Loc
  /-- Intrinsic branch/BTI/GCS control-flow writes. -/
  branchControlWrites : List Loc
  hasNonContentWrite : Bool
  hasSysRegWrite : Bool
  /-- Derived from `ctrlDeps`: whether any user-content register can influence non-content control.
      -/
  hasDataDepNonContentControl : Bool
  eventShape : EventShape
  /-- Flags cache-maintenance operand forms feeding `gap.c6-maint` / `maintTrace`. -/
  isCacheMaintOperandForm : Bool
  calls : List CallKind
  raises : Bool
  choiceCount : Nat
  invisibleChoiceCount : Nat

/-- Pure, computable per-form classifier over a kernel-checked `FormWitness`. -/
def classifyForm {form : Form} (W : FormWitness form) : FormClassRow :=
  let userReads := W.spec.reads.filter isUserContentLoc
  let readsUC := !userReads.isEmpty
  let nonContentW := W.effects.writes.filter (fun l => !isUserContentLoc l)
  let intrinsicNCW := nonContentW.filter (fun l => !isEntryTrapBoilerplateLoc l)
  let speW := intrinsicNCW.filter isSpeProfileLoc
  let branchW := intrinsicNCW.filter isBranchControlLoc
  let hasNonContentW := !intrinsicNCW.isEmpty
  let hasSysRegW := W.effects.writes.any isIntrinsicSysRegLoc ||
    (W.effects.calls.any (· == .sys) && !isSysRegReadOnlyForm form)
  let shape := classifyEventShape W.effects.calls W.effects.raises
  let isCacheMaint :=
    isCacheMaintForm form &&
      W.effects.calls.any (fun c => c == .sys || c == .userSys)
  let hasMem := W.effects.calls.any isExplicitMemCall
  let hasPac := W.effects.calls.any (· == .pac)
  let addrDeps :=
    if isCacheMaint then allGprLocs
    else if hasMem then userReads
    else []
  let ctrlDeps :=
    if isCacheMaint then allGprLocs
    else if hasMem || shape == .branchControl || hasPac then userReads
    else []
  let hasDataDepCtrl := ctrlDeps.any isUserContentLoc
  { form := form
    readsUserContent := readsUC
    addrDeps := addrDeps
    ctrlDeps := ctrlDeps
    nonContentWrites := nonContentW
    intrinsicNonContentWrites := intrinsicNCW
    speProfileWrites := speW
    branchControlWrites := branchW
    hasNonContentWrite := hasNonContentW
    hasSysRegWrite := hasSysRegW
    hasDataDepNonContentControl := hasDataDepCtrl
    eventShape := shape
    isCacheMaintOperandForm := isCacheMaint
    calls := W.effects.calls
    raises := W.effects.raises
    choiceCount := W.effects.choices.length
    invisibleChoiceCount := W.effects.invisible.length }

/-! ## 4. Soundness interface & kernel-checked `pureEntryGuardOnly` theorems -/

/-- Paired-cycle soundness contract for a classification row (format requested by `burn-5`, `8b22`):
two states agreeing on `addrDeps`, `ctrlDeps`, non-content registers (`UserContentRegsEq`), memory,
and oracle state produce equal `cycleLeak` on any `Prog.Safe` execution of the form. -/
def FormClassSound {form : Form} (row : FormClassRow) (W : FormWitness form) : Prop :=
  row = classifyForm W ∧
  ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases →
    ∀ (real : Type) [SailReal real] (x : W.spec.Fields) (s1 s2 t1 t2 : State),
      (c.prog real x).Safe →
      UserContentRegsEq s1.regs s2.regs →
      Agree row.addrDeps s1.regs s2.regs →
      Agree row.ctrlDeps s1.regs s2.regs →
      s1.mem = s2.mem →
      s1.choiceState = s2.choiceState →
      s1.choiceOcc = s2.choiceOcc →
      (c.prog real x).run s1 = .ok () t1 →
      (c.prog real x).run s2 = .ok () t2 →
      cycleLeak s1 t1 = cycleLeak s2 t2

/-- `UserContentRegsEq` implies equal `_PC` (since `_PC` is outside `userContentOf`). -/
theorem userContentRegsEq_pc {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) : r1._PC = r2._PC := by
  have hpc := congrArg Regs._PC h
  exact hpc.symm

/-- If a form is classified `.pureNoEvents` or `.pureEntryGuardOnly`, every call in
`W.effects.calls` satisfies `isEntryGuardCall`. -/
theorem pureOrEntryGuard_calls {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly) :
    W.effects.calls.all isEntryGuardCall = true := by
  unfold classifyForm classifyEventShape at hpure
  by_cases h1 : (W.effects.calls.isEmpty && !W.effects.raises) = true
  · simp only [Bool.and_eq_true] at h1
    rw [List.isEmpty_iff.mp h1.1]
    rfl
  · by_cases h2 : W.effects.calls.all isEntryGuardCall = true
    · exact h2
    · exfalso
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hpure
      rcases hpure with hp | hp
      · exact (classifyNonGuard_ne_pure _ _ _ _ _ _).1 hp
      · exact (classifyNonGuard_ne_pure _ _ _ _ _ _).2 hp

/-- A `SailM` action never returns `.ok`. -/
private abbrev ActionNoOk {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s ≠ .ok a t

private theorem noOk_bind_r {α β : Type} {x : SailM α} {k : α → SailM β}
    (hk : ∀ a, ActionNoOk (k a)) :
    ActionNoOk (x >>= k) := by
  intro s b t h
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp only [EStateM.bind, ox] at h; cases h
  | ok a u => simp only [EStateM.bind, ox] at h; exact hk a u b t h

/-- `AArch64_BranchTargetException` always unwinds via `AArch64_TakeException` and never returns
    `.ok`. -/
theorem branchTargetException_noOk (va : BitVec 52) :
    ∀ s a t, AArch64_BranchTargetException va s ≠ .ok a t := by
  unfold AArch64_BranchTargetException
  refine noOk_bind_r fun _ => noOk_bind_r fun _ => noOk_bind_r fun _ =>
    noOk_bind_r fun _ => noOk_bind_r fun target_el =>
      IsaWitness.Std.UserView.Decode.takeException_noOk target_el _ _ _

/-- `AArch64_AdvSIMDFPAccessTrap` always unwinds via `AArch64_TakeException` and never returns
    `.ok`. -/
theorem fpAccessTrap_noOk (target : BitVec 2) :
    ∀ s a t, AArch64_AdvSIMDFPAccessTrap target s ≠ .ok a t := by
  unfold AArch64_AdvSIMDFPAccessTrap
  refine noOk_bind_r fun _ => noOk_bind_r fun _ => noOk_bind_r fun route_to_el2 => ?_
  cases route_to_el2 with
  | true =>
    simp only [↓reduceIte]
    exact noOk_bind_r fun _ => IsaWitness.Std.UserView.Decode.takeException_noOk _ _ _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact noOk_bind_r fun _ => noOk_bind_r fun _ =>
      IsaWitness.Std.UserView.Decode.takeException_noOk _ _ _ _

/-- Every entry-guard `Call` (`branchTargetException`, `fpAccessTrap`, `takeException`)
unwinds via `AArch64_TakeException` and never returns `.ok`. -/
theorem entryGuardCall_noOk {α : Type} (c : Call α) (hc : isEntryGuardCall c.kind = true) :
    ∀ s a t, c.run s ≠ .ok a t := by
  cases c with
  | exc e =>
    cases e with
    | branchTargetException va => exact branchTargetException_noOk va
    | fpAccessTrap el => exact fpAccessTrap_noOk el
    | takeException el rec ret off => exact IsaWitness.Std.UserView.Decode.takeException_noOk el rec
        ret off
    | callSupervisor _ | softwareBreakpoint _ | spAlignmentFault | undefinedFault
    | systemAccessTrap _ _ | checkSupervisorTrap _ | alignmentAbort _ _ =>
      simp [Call.kind, Exc.kind, isEntryGuardCall] at hc
  | mem m =>
    cases m <;> simp [Call.kind, Mem.Call.kind, isEntryGuardCall] at hc
  | sys op =>
    cases op <;> simp [Call.kind, isEntryGuardCall] at hc
  | userSys op =>
    cases op <;> simp [Call.kind, isEntryGuardCall] at hc
  | barrier _ | barrierExt _ | profile _ | debug _ | failDsbTransaction | pac _ | query _ | defect
      _ =>
    simp [Call.kind, isEntryGuardCall] at hc

private theorem occLabel_events (k : Nat) (s : State) :
    ∃ l s', (PreSail.occLabel k : SailM ChoiceLabel) s = .ok l s' ∧ s'.events = s.events := by
  refine ⟨_, _, rfl, ?_⟩
  rfl

/-- `skipSites` never appends to `events`. -/
theorem skipSites_events (ks : List Nat) (s t : State)
    (h : skipSites ks s = .ok () t) : t.events = s.events := by
  induction ks generalizing s with
  | nil =>
    simp only [skipSites, pure, EStateM.pure] at h
    cases h; rfl
  | cons k ks ih =>
    obtain ⟨l, s', hocc, hev⟩ := occLabel_events k s
    simp only [skipSites, bind, EStateM.bind, hocc] at h
    exact (ih s' h).trans hev

/-- Any `Prog` whose `Calls` are all entry-guard calls (`branchTargetException`, `fpAccessTrap`,
`takeException`) never appends to `events` on any `.ok () t` execution. -/
theorem prog_entryGuardOnly_events (p : Prog) (cs : List CallKind)
    (hcalls : p.Calls cs) (hguard : cs.all isEntryGuardCall = true)
    (hsafe : p.Safe) (s t : State) (hrun : p.run s = .ok () t) : t.events = s.events := by
  induction p generalizing s with
  | done =>
    simp only [Prog.run, pure, EStateM.pure] at hrun
    cases hrun; rfl
  | setRegs g fp frames k ih =>
    cases hcalls with
    | setRegs hk =>
      cases hsafe with
      | setRegs hs =>
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
          set, MonadStateOf.set, EStateM.set] at hrun
        exact ih hk hs { s with regs := g s s.regs } hrun
  | bump site k ih =>
    cases hcalls with
    | bump hk =>
      cases hsafe with
      | bump hs =>
        obtain ⟨l, s', hocc, hev⟩ := occLabel_events site s
        simp only [Prog.run, bind, EStateM.bind, hocc] at hrun
        exact (ih hk hs s' hrun).trans hev
  | skip ks k ih =>
    cases hcalls with
    | skip hk =>
      cases hsafe with
      | skip hs =>
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
        cases o : skipSites (ks s.regs) s with
        | error e u => rw [o] at hrun; cases hrun
        | ok a u =>
          rw [o] at hrun
          exact (ih hk hs u hrun).trans (skipSites_events (ks s.regs) s u o)
  | peek f k ih =>
    cases hcalls with
    | peek hk =>
      cases hsafe with
      | peek hs =>
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
        exact ih (f s.regs) (hk (f s.regs)) (hs (f s.regs)) s hrun
  | choose site u k ih =>
    cases hcalls with
    | choose hk =>
      cases hsafe with
      | choose hu hs =>
        obtain ⟨l, s', hocc, hev⟩ := occLabel_events site s
        obtain ⟨v, hv⟩ := undef_pure u hu l s'
        simp only [Prog.run, bind, EStateM.bind, hocc] at hrun; rw [hv] at hrun
        exact (ih v (hk v) (hs v) s' hrun).trans hev
  | test c t' e' iht ihe =>
    cases hcalls with
    | test hct hce =>
      cases hsafe with
      | test hst hse =>
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
        by_cases hc : c s = true
        · simp only [hc, ite_true] at hrun; exact iht hct hst s hrun
        · simp only [hc] at hrun; exact ihe hce hse s hrun
  | call c k _ =>
    cases hcalls with
    | call hmem _ =>
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
      cases o : (c s).run s with
      | error e u => rw [o] at hrun; cases hrun
      | ok a u =>
        have hgc : isEntryGuardCall (c s).kind = true :=
          List.all_eq_true.mp hguard (c s).kind (hmem s)
        exact False.elim (entryGuardCall_noOk (c s) hgc s a u o)
  | raise e =>
    simp only [Prog.run] at hrun
    cases hrun

/-- Every `.pureNoEvents` or `.pureEntryGuardOnly` form produces an empty `eventDelta` on any
`.ok () t` decode-execute step (covers all 130 pure integer ALU, SIMD/FP, and `bti` forms). -/
theorem pureOrEntryGuard_eventDelta_empty {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (c : Case W.spec.Fields) (hc : c ∈ W.spec.cases) (real : Type) [SailReal real]
    (x : W.spec.Fields) (hsafe : (c.prog real x).Safe) (s t : State)
    (hrun : (c.prog real x).run s = .ok () t) :
    eventDelta s t = [] := by
  have hguard := pureOrEntryGuard_calls W hpure
  have hpc := W.effects.calls_ok c hc real x
  have hev := prog_entryGuardOnly_events (c.prog real x) W.effects.calls hpc hguard hsafe s t hrun
  unfold eventDelta
  rw [hev]
  simp [Array.extract_eq_empty_of_le]

/-- Automatic kernel-checked `FormClassSound` for every `.pureNoEvents` or `.pureEntryGuardOnly`
form (discharges 130/235 admitted EL0 forms immediately). -/
theorem pureOrEntryGuard_formClassSound {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly) :
    FormClassSound (classifyForm W) W := by
  refine ⟨rfl, ?_⟩
  intro c hc real _ x s1 s2 t1 t2 hsafe hregs _ _ _ _ _ hrun1 hrun2
  have he1 := pureOrEntryGuard_eventDelta_empty W hpure c hc real x hsafe s1 t1 hrun1
  have he2 := pureOrEntryGuard_eventDelta_empty W hpure c hc real x hsafe s2 t2 hrun2
  have hpc := userContentRegsEq_pc hregs
  simp only [cycleLeak, he1, he2, hpc]


end IsaWitness.Std.Leak
end
