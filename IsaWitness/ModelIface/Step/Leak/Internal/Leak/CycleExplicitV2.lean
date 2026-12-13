/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2`: Layered explicit-access classifier
    (ASIMD + STXR/STLXR)

Layers the approved soundness corrections on top of `IsaWitness.Std.UserView.Leak.Internal.Leak`
    without modifying
`Leak.lean` (keeping `Leak.isExplicit` intact as the pre-fix reference control):
1. `isExplicitV2`: classifies both `.AK_explicit _` (GPR) and `.AK_arch (.SAcc_ASIMD _)` (SIMD/FP)
   as explicit data accesses, with derived `nonDataReadBytesV2` and `dataVATraceV2`.
2. `exclStoreAttempt` / `exclStoreObservedTrace`: records the single architectural store-exclusive
   attempt tuple `(some ea.toNat, width, true)` from the reached `STXR`/`STLXR` execute address
   before the exclusive-monitor test, observed on both monitor-pass and monitor-fail.
3. `ActionLeakPreservedV2` and `UserCycleLeakDeterminedV2`: layered cycle-leak obligations using
   `nonDataReadBytesV2` and `dataVATraceV2`.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-- Corrected explicit-access classifier: GPR (`.AK_explicit _`) and SIMD/FP
(`.AK_arch (.SAcc_ASIMD _)`) data accesses are explicit; instruction fetch, page-table walks,
and other architectural accesses are non-explicit. -/
def isExplicitV2 : Access_kind arm_acc_type → Bool
  | .AK_explicit _ => true
  | .AK_arch (.SAcc_ASIMD _) => true
  | _ => false

theorem isExplicitV2_explicit (ek : Explicit_access_kind) :
    isExplicitV2 (.AK_explicit ek) = true := by rfl

theorem isExplicitV2_asimd (sv : Bool) :
    isExplicitV2 (.AK_arch (.SAcc_ASIMD sv)) = true := by rfl

theorem isExplicitV2_ttw :
    isExplicitV2 (.AK_ttw ()) = false := by rfl

theorem isExplicitV2_ifetch :
    isExplicitV2 (.AK_ifetch ()) = false := by rfl

/-- Non-data read bytes under `isExplicitV2` (fetch, walk, and non-data architectural reads;
excludes both GPR and ASIMD explicit data reads). -/
def nonDataReadBytesV2 (es : List Event) : List Nat :=
  es.flatMap fun
    | e@(.memRead _ _ _ k _) => if isExplicitV2 k then [] else readBytes e
    | _ => []

/-- Virtual-address trace of explicit data accesses under `isExplicitV2` (includes both GPR and
ASIMD explicit reads and writes). -/
def dataVATraceV2 (es : List Event) : List (Option Nat × Nat × Bool) :=
  es.filterMap fun
    | .memRead _ n va k _ => if isExplicitV2 k then some (va, n, false) else none
    | .memWrite _ n va k _ _ => if isExplicitV2 k then some (va, n, true) else none
    | _ => none

theorem nonDataReadBytesV2_nil : nonDataReadBytesV2 [] = [] := by rfl

theorem nonDataReadBytesV2_append (l1 l2 : List Event) :
    nonDataReadBytesV2 (l1 ++ l2) = nonDataReadBytesV2 l1 ++ nonDataReadBytesV2 l2 := by
  simp [nonDataReadBytesV2, List.flatMap_append]

theorem dataVATraceV2_nil : dataVATraceV2 [] = [] := by rfl

theorem dataVATraceV2_append (l1 l2 : List Event) :
    dataVATraceV2 (l1 ++ l2) = dataVATraceV2 l1 ++ dataVATraceV2 l2 := by
  simp [dataVATraceV2, List.filterMap_append]

theorem dataVATraceV2_memRead_explicit (pa n : Nat) (va : Option Nat)
    (ek : Explicit_access_kind) (tag : Bool) :
    dataVATraceV2 [.memRead pa n va (.AK_explicit ek) tag] = [(va, n, false)] := by rfl

theorem dataVATraceV2_memWrite_explicit (pa n : Nat) (va : Option Nat)
    (ek : Explicit_access_kind) (v : Option (BitVec (8 * n))) (tag : Bool) :
    dataVATraceV2 [.memWrite pa n va (.AK_explicit ek) v tag] = [(va, n, true)] := by rfl

theorem dataVATraceV2_memRead_asimd (pa n : Nat) (va : Option Nat) (sv tag : Bool) :
    dataVATraceV2 [.memRead pa n va (.AK_arch (.SAcc_ASIMD sv)) tag] = [(va, n, false)] := by rfl

theorem dataVATraceV2_memWrite_asimd (pa n : Nat) (va : Option Nat) (sv : Bool)
    (v : Option (BitVec (8 * n))) (tag : Bool) :
    dataVATraceV2 [.memWrite pa n va (.AK_arch (.SAcc_ASIMD sv)) v tag] = [(va, n, true)] := by rfl

theorem nonDataReadBytesV2_memRead_asimd (pa n : Nat) (va : Option Nat) (sv tag : Bool) :
    nonDataReadBytesV2 [.memRead pa n va (.AK_arch (.SAcc_ASIMD sv)) tag] = [] := by rfl

/-- Single architectural store-exclusive attempt tuple `(some ea.toNat, width, true)` from the
reached `STXR`/`STLXR` execute address before the exclusive-monitor test. -/
def exclStoreAttempt (ea : BitVec 64) (width : Nat) : Option Nat × Nat × Bool :=
  (some ea.toNat, width, true)

/-- Store-exclusive observed VA trace: always records `exclStoreAttempt ea width` once on both
monitor-pass and monitor-fail, retaining the real event delta for physical/TTW effects. -/
def exclStoreObservedTrace (ea : BitVec 64) (width : Nat) : List (Option Nat × Nat × Bool) :=
  [exclStoreAttempt ea width]

theorem exclStoreAttempt_inj {ea1 ea2 : BitVec 64} {w1 w2 : Nat}
    (h : exclStoreAttempt ea1 w1 = exclStoreAttempt ea2 w2) :
    ea1 = ea2 ∧ w1 = w2 := by
  simp only [exclStoreAttempt, Prod.mk.injEq, Option.some.injEq] at h
  exact ⟨BitVec.eq_of_toNat_eq h.1, h.2.1⟩

/-- Layered `ActionLeakPreserved` using `nonDataReadBytesV2` and `dataVATraceV2`. -/
def ActionLeakPreservedV2 (action : SailM Unit) : Prop :=
  ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
    LowEq D s1 s2 →
    action s1 = .ok () t1 →
    action s2 = .ok () t2 →
    (∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) →
    dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2) →
    maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
    t1.regs._PC = t2.regs._PC →
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

/-- Layered `UserCycleLeakDetermined` using `nonDataReadBytesV2` and `dataVATraceV2`. -/
def UserCycleLeakDeterminedV2 (real : Type) [SailReal real] : Prop :=
  ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
    s1.regs.PSTATE.EL = 0#2 → Register.__tlb_enabled.get s1.regs = false →
    LowEq D s1 s2 →
    (__TopLevel (real := real) () : SailM Unit) s1 = .ok () t1 →
    (__TopLevel (real := real) () : SailM Unit) s2 = .ok () t2 →
    (∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) →
    dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2) →
    maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
    t1.regs._PC = t2.regs._PC →
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2


theorem isExplicitV2_arch_other (a : arm_acc_type)
    (h : ∀ sv, a ≠ .SAcc_ASIMD sv) :
    isExplicitV2 (.AK_arch a) = false := by
  cases a with
  | SAcc_ASIMD sv => exact False.elim (h sv rfl)
  | _ => rfl

theorem dataVATraceV2_memRead (pa n : Nat) (va : Option Nat) (k : Access_kind arm_acc_type)
    (tag : Bool) :
    dataVATraceV2 [.memRead pa n va k tag] = if isExplicitV2 k then [(va, n, false)] else [] := by
  cases h : isExplicitV2 k <;> simp [dataVATraceV2, h]

theorem dataVATraceV2_memWrite (pa n : Nat) (va : Option Nat) (k : Access_kind arm_acc_type)
    (v : Option (BitVec (8 * n))) (tag : Bool) :
    dataVATraceV2 [.memWrite pa n va k v tag] = if isExplicitV2 k then [(va, n, true)] else [] := by
  cases h : isExplicitV2 k <;> simp [dataVATraceV2, h]

theorem nonDataReadBytesV2_memRead (pa n : Nat) (va : Option Nat) (k : Access_kind arm_acc_type)
    (tag : Bool) :
    nonDataReadBytesV2 [.memRead pa n va k tag] = if isExplicitV2 k then [] else List.range' pa n :=
      by
  simp only [nonDataReadBytesV2, List.flatMap_cons, List.flatMap_nil, List.append_nil, readBytes]

theorem exclStoreAttempt_def (ea : BitVec 64) (width : Nat) :
    exclStoreAttempt ea width = (some ea.toNat, width, true) := by rfl

theorem exclStoreObservedTrace_def (ea : BitVec 64) (width : Nat) :
    exclStoreObservedTrace ea width = [(some ea.toNat, width, true)] := by rfl


end IsaWitness.Std.Leak
end
