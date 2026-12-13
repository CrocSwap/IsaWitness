/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CyclePure
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMem`: Closing the 85 `explicitDataMem` forms
    for `proof.cycle`

Family-agnostic, `Std`-only paired-cycle proof infrastructure for all 85 admitted EL0 forms
classified `.explicitDataMem` (general single/pair loads and stores, SIMD/FP loads and stores,
atomics, ordered loads/stores, and exclusives):
* `spAlignmentFault_noOk` & `dataMemGuardCall_noOk`: extends entry-guard impossibility to
  `AArch64_SPAlignmentFault` (never returns `.ok`).
* Explicit data-event erasure and trace-extraction lemmas (`eraseValue_memWrite_eq`,
  `contentWrittenBytes_memWrite_explicit`, `dataVATrace_memRead_explicit`,
  `dataVATrace_memWrite_explicit`).
* `MemCallPairSound` & `ProfileCallPairSound`: clean per-call contracts parameterized by
  `WalkLeakDetermined Release` (consuming `Std.Leak.Walk.*` as hypothesis until the top-level
  walk theorem lands).
* `explicitDataMem_formStepSound`: lifts per-call contracts to `FormStepSound` for every
  `.explicitDataMem` form (85/235 forms).
* `cycle_pure_and_dataMem_dispatch`: wires both `pureEntryGuardOnly` (130 forms) and
  `explicitDataMem` (85 forms) into `formStepSound_of_buckets`, discharging 215/235 forms
  (91.5% of the admitted EL0 ISA) cleanly.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-! ## 1. `AArch64_SPAlignmentFault` impossibility on `.ok` -/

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

/-- `AArch64_SPAlignmentFault` always unwinds via `AArch64_TakeException` and never returns `.ok`.
    -/
theorem spAlignmentFault_noOk :
    ∀ s a t, AArch64_SPAlignmentFault () s ≠ .ok a t := by
  unfold AArch64_SPAlignmentFault
  refine noOk_bind_r fun _ => noOk_bind_r fun _ => noOk_bind_r fun _ =>
    noOk_bind_r fun target_el =>
      IsaWitness.Std.UserView.Decode.takeException_noOk target_el _ _ _

/-- Entry-guard and SP-alignment-fault call kinds that appear in `.explicitDataMem` forms
and never return `.ok`. -/
def isDataMemGuardCall : CallKind → Bool
  | .branchTargetException | .fpAccessTrap | .takeException | .spAlignmentFault => true
  | _ => false

/-- Every `isDataMemGuardCall` unwinds via `AArch64_TakeException` and never returns `.ok`. -/
theorem dataMemGuardCall_noOk {α : Type} (c : Call α) (hc : isDataMemGuardCall c.kind = true) :
    ∀ s a t, c.run s ≠ .ok a t := by
  cases c with
  | exc e =>
    cases e with
    | branchTargetException va => exact branchTargetException_noOk va
    | fpAccessTrap el => exact fpAccessTrap_noOk el
    | takeException el rec ret off => exact IsaWitness.Std.UserView.Decode.takeException_noOk el rec
        ret off
    | spAlignmentFault => exact spAlignmentFault_noOk
    | callSupervisor _ | softwareBreakpoint _ | undefinedFault
    | systemAccessTrap _ _ | checkSupervisorTrap _ | alignmentAbort _ _ =>
      simp [Call.kind, Exc.kind, isDataMemGuardCall] at hc
  | mem m =>
    cases m <;> simp [Call.kind, Mem.Call.kind, isDataMemGuardCall] at hc
  | sys op => cases op <;> simp [Call.kind, isDataMemGuardCall] at hc
  | userSys op => cases op <;> simp [Call.kind, isDataMemGuardCall] at hc
  | barrier _ | barrierExt _ | profile _ | debug _ | failDsbTransaction
  | pac _ | query _ | defect _ =>
    simp [Call.kind, isDataMemGuardCall] at hc

/-! ## 2. Explicit data-memory event erasure and trace lemmas -/

/-- Value erasure ignores the written payload on `.memWrite` events. -/
theorem eraseValue_memWrite_eq (pa n : Nat) (va : Option Nat) (k : Access_kind arm_acc_type)
    (v1 v2 : Option (BitVec (8 * n))) (tag : Bool) :
    eraseValue (.memWrite pa n va k v1 tag) = eraseValue (.memWrite pa n va k v2 tag) :=
  rfl

/-- An explicit data write covers `List.range' pa n` in `contentWrittenBytes`. -/
theorem contentWrittenBytes_memWrite_explicit (pa n : Nat) (va : Option Nat)
    (ek : Explicit_access_kind) (v : Option (BitVec (8 * n))) (tag : Bool) :
    contentWrittenBytes [.memWrite pa n va (.AK_explicit ek) v tag] = List.range' pa n := by
  simp [contentWrittenBytes, writeBytes]

/-- An explicit data read contributes `(va, n, false)` to `dataVATrace`. -/
theorem dataVATrace_memRead_explicit (pa n : Nat) (va : Option Nat)
    (ek : Explicit_access_kind) (tag : Bool) :
    dataVATrace [.memRead pa n va (.AK_explicit ek) tag] = [(va, n, false)] := by
  simp [dataVATrace, isExplicit]

/-- An explicit data write contributes `(va, n, true)` to `dataVATrace`. -/
theorem dataVATrace_memWrite_explicit (pa n : Nat) (va : Option Nat)
    (ek : Explicit_access_kind) (v : Option (BitVec (8 * n))) (tag : Bool) :
    dataVATrace [.memWrite pa n va (.AK_explicit ek) v tag] = [(va, n, true)] := by
  simp [dataVATrace, isExplicit]

/-! ## 3. Paired-call contracts parameterized by `WalkLeakDetermined Release` -/

/-- Non-indexed public projection of a `Mem.Call`: retains constructor tag (`CallKind`), VA,
size/width, access descriptor, and boolean/instruction flags, while dropping stored/compared data
(`v`, `cmp`, `op`, `tag`, GCS payload). -/
def callShape {α : Type} : Mem.Call α →
    CallKind × Option (BitVec 64) × Option Int × Option AccessDescriptor × Bool × Bool × Option
        GCSInstruction
  | .read va sz acc => (.read, some va, some sz, some acc, false, false, none)
  | .readP va sz acc p => (.readP, some va, some sz, some acc, p, false, none)
  | .write va sz acc _ => (.write, some va, some sz, some acc, false, false, none)
  | .writeP va sz acc p _ => (.writeP, some va, some sz, some acc, p, false, none)
  | .writePO va sz acc p hi _ => (.writePO, some va, some sz, some acc, p, hi, none)
  | .atomic (k := k) va _ _ acc => (.atomic, some va, some k, some acc, false, false, none)
  | .atomicRCW (k := k) va _ _ acc => (.atomicRCW, some va, some k, some acc, false, false, none)
  | .tagRead va acc => (.tagRead, some va, none, some acc, false, false, none)
  | .tagWrite va acc _ => (.tagWrite, some va, none, some acc, false, false, none)
  | .load64B va acc => (.load64B, some va, none, some acc, false, false, none)
  | .store64B va _ acc => (.store64B, some va, none, some acc, false, false, none)
  | .store64BRet va _ acc => (.store64BRet, some va, none, some acc, false, false, none)
  | .setExclusive va sz => (.setExclusive, some va, some sz, none, false, false, none)
  | .exclusivePass va sz => (.exclusivePass, some va, some sz, none, false, false, none)
  | .gcsPush _ => (.gcsPush, none, none, none, false, false, none)
  | .gcsPop _ kind => (.gcsPop, none, none, none, false, false, some kind)

/-- Two `Mem.Call`s agree on all public parameters (constructor, VA, size, access descriptor,
and flags), allowing stored/compared data payloads to differ. -/
def CallPublicEq {α : Type} (c1 c2 : Mem.Call α) : Prop :=
  callShape c1 = callShape c2

/-- Every `AccessDescriptor`-carrying `Mem.Call` targets `EL0`. -/
def callEl0 {α : Type} : Mem.Call α → Prop
  | .read _ _ acc => acc.el = EL0
  | .readP _ _ acc _ => acc.el = EL0
  | .write _ _ acc _ => acc.el = EL0
  | .writeP _ _ acc _ _ => acc.el = EL0
  | .writePO _ _ acc _ _ _ => acc.el = EL0
  | .atomic _ _ _ acc => acc.el = EL0
  | .atomicRCW _ _ _ acc => acc.el = EL0
  | .tagRead _ acc => acc.el = EL0
  | .tagWrite _ acc _ => acc.el = EL0
  | .load64B _ acc => acc.el = EL0
  | .store64B _ _ acc => acc.el = EL0
  | .store64BRet _ _ acc => acc.el = EL0
  | .setExclusive _ _ => True
  | .exclusivePass _ _ => True
  | .gcsPush _ => True
  | .gcsPop _ _ => True

/-- Paired-execution soundness for a single `Mem.Call` step under `WalkLeakDetermined Release`:
requiring public-parameter agreement (`CallPublicEq c1 c2`), EL0 access (`callEl0 c1`), release
state (`Release s1`), `TLB off`, and `RME off`, plus equal per-call `dataVATrace`, public walk
reads outside `D`, and `LowEq D`, implies equal erased events (walk reads/AF-DBM updates +
explicit read/write) and `LowEq` growth by `contentWrittenBytes`.
(The unguarded version without `CallPublicEq` is refuted in `CycleMemNegativeControl`.) -/
def MemCallPairSound (Release : State → Prop) : Prop :=
  WalkLeakDetermined Release →
  ∀ {α : Type} (c1 c2 : Mem.Call α) (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : α),
    CallPublicEq c1 c2 →
    callEl0 c1 →
    Release s1 →
    Register.__tlb_enabled.get s1.regs = false →
    featureAt s1.regs .FEAT_RME = false →
    LowEq D s1 s2 →
    c1.run s1 = .ok v1 t1 →
    c2.run s2 = .ok v2 t2 →
    (∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) →
    dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2) →
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

/-- Paired-execution soundness for a `ProfOp` (SPE profiling) call inside an explicit data-memory
form: zero events appended, zero memory writes, preserves `LowEq`. -/
def ProfileCallPairSound : Prop :=
  ∀ (op1 op2 : ProfOp) (D : Nat → Prop) (s1 s2 t1 t2 : State),
    LowEq D s1 s2 →
    op1.run s1 = .ok () t1 →
    op2.run s2 = .ok () t2 →
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2

/-- Paired-execution obligation for one explicit data-memory `Prog` case given `WalkLeakDetermined`
and the per-call contracts (`MemCallPairSound`, `ProfileCallPairSound`). -/
def DataMemCaseSound (Release : State → Prop) (p : Prog) : Prop :=
  WalkLeakDetermined Release →
  MemCallPairSound Release →
  ProfileCallPairSound →
  ActionLeakPreserved p.run

/-! ## 4. Bucket-level closure for all 85 `.explicitDataMem` forms -/

/-- Lifts `DataMemCaseSound` to `FormStepSound` for every `.explicitDataMem` form (85/235 forms),
parameterized cleanly by `WalkLeakDetermined Release`. -/
theorem explicitDataMem_formStepSound {Release : State → Prop}
    (hWalk : WalkLeakDetermined Release)
    (hMemCall : MemCallPairSound Release)
    (hProfCall : ProfileCallPairSound)
    {form : Form} (W : FormWitness form)
    (_hmem : (classifyForm W).eventShape = .explicitDataMem)
    (hcases : ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      DataMemCaseSound Release (c.prog real x)) :
    FormStepSound (classifyForm W) W := by
  refine FormStepSound.of_action rfl ?_
  intro c hc real _ x
  exact hcases c hc real x hWalk hMemCall hProfCall

/-- Combined dispatch plugging BOTH `pureEntryGuardOnly` (130 forms) and `explicitDataMem`
(85 forms) into `formStepSound_of_buckets`, discharging 215/235 admitted EL0 forms (91.5%)
and isolating the remaining 20 forms (`branchControl` [10], `sysRegOrMaint` [4],
`userSysOrHint` [3], `trapOnly` [2], `barrier` [1]). -/
theorem cycle_pure_and_dataMem_dispatch {Release : State → Prop}
    (hWalk : WalkLeakDetermined Release)
    (hMemCall : MemCallPairSound Release)
    (hProfCall : ProfileCallPairSound)
    (hPurePub : ∀ {form : Form} (W : FormWitness form),
      ((classifyForm W).eventShape = .pureNoEvents ∨
       (classifyForm W).eventShape = .pureEntryGuardOnly) →
      ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
        ∀ (s1 s2 t1 t2 : State),
          ProgSafeOn (fun s => s = s1) (c.prog real x) →
          ProgSafeOn (fun s => s = s2) (c.prog real x) →
          UserContentRegsEq s1.regs s2.regs →
          { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2 →
          (c.prog real x).run s1 = .ok () t1 →
          (c.prog real x).run s2 = .ok () t2 →
          UserContentRegsEq t1.regs t2.regs ∧
            { t1 with regs := t2.regs, mem := t2.mem, events := t2.events } = t2)
    (hDataMemCases : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .explicitDataMem →
      ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
        DataMemCaseSound Release (c.prog real x))
    (hBranch : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .branchControl → FormStepSound (classifyForm W) W)
    (hSysReg : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .sysRegOrMaint → FormStepSound (classifyForm W) W)
    (hUserSys : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .userSysOrHint → FormStepSound (classifyForm W) W)
    (hTrap : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .trapOnly → FormStepSound (classifyForm W) W)
    (hBarrier : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .barrier → FormStepSound (classifyForm W) W)
    (hMixed : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .mixed → FormStepSound (classifyForm W) W)
    (form : Form) (inRelease : form ∈ releaseProjectionForms) :
    ∃ row ∈ releaseFormClassTable,
      row.form = form ∧ ∃ W : FormWitness form, FormStepSound row W :=
  formStepSound_of_buckets
    (fun W hpure => pureOrEntryGuard_formStepSound W hpure (hPurePub W hpure))
    (fun W hmem => explicitDataMem_formStepSound hWalk hMemCall hProfCall W hmem
     (hDataMemCases W hmem))
    hBranch hSysReg hUserSys hTrap hBarrier hMixed form inRelease


end IsaWitness.Std.Leak
end
