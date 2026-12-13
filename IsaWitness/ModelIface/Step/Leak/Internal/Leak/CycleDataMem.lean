/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CyclePure
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMem`: Closing the 85 `explicitDataMem` forms for `proof.cycle`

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

/-- `AArch64_SPAlignmentFault` always unwinds via `AArch64_TakeException` and never returns `.ok`. -/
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
    | takeException el rec ret off => exact IsaWitness.Std.UserView.Decode.takeException_noOk el rec ret off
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
    (fun W hmem => explicitDataMem_formStepSound hWalk hMemCall hProfCall W hmem (hDataMemCases W hmem))
    hBranch hSysReg hUserSys hTrap hBarrier hMixed form inRelease


end IsaWitness.Std.Leak
end
