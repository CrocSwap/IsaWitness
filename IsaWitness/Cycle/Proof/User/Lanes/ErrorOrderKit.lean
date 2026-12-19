/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.RangeTransfer.Defs

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `ErrorOrderKit` — `ErrorOrder` combinators for SIMD structure ops -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.SimdReg IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

theorem errorOrder_done : ErrorOrder .done := trivial
theorem errorOrder_raise {e} : ErrorOrder (.raise e) := trivial
theorem errorOrder_bump {site p} (h : ErrorOrder p) : ErrorOrder (.bump site p) := h
theorem errorOrder_skip {fs p} (h : ErrorOrder p) : ErrorOrder (.skip fs p) := h
theorem errorOrder_peek {α f} {k : α → Prog} (h : ∀ v, ErrorOrder (k v)) :
    ErrorOrder (.peek f k) := h
theorem errorOrder_choose {α site d} {k : α → Prog} (h : ∀ v, ErrorOrder (k v)) :
    ErrorOrder (.choose site d k) := h
theorem errorOrder_test {c t e} (ht : ErrorOrder t) (he : ErrorOrder e) :
    ErrorOrder (.test c t e) := ⟨ht, he⟩
theorem errorOrder_testRegs {f t e} (ht : ErrorOrder t) (he : ErrorOrder e) :
    ErrorOrder (testRegs f t e) := ⟨ht, he⟩

theorem errorOrder_setRegs_see {g k} (h : ErrorOrder k) :
    ErrorOrder (.setRegs g [.bInt .SEE] k) := .inl ⟨rfl, h⟩

theorem errorOrder_setRegs_tail {g fp k} (hc : k.Calls []) (hr : k.Raises []) :
    ErrorOrder (.setRegs g fp k) := .inr ⟨hc, hr⟩

theorem errorOrder_call_nonTaken {α c} {k : α → Prog}
    (hnt : ∀ s, ¬ PartTakenTerm (c s)) (hk : ∀ v, ErrorOrder (k v)) :
    ErrorOrder (.call c k) := .inl ⟨hnt, hk⟩

theorem errorOrder_call_taken {α c} {k : α → Prog}
    (ht : ∀ s, PartTakenTerm (c s)) (hk : ∀ v, (k v).Calls [] ∧ (k v).Raises []) :
    ErrorOrder (.call c k) := .inr ⟨ht, hk⟩

theorem errorOrder_bumps (sites : List Nat) {p : Prog} (h : ErrorOrder p) :
    ErrorOrder (BtiStep.bumps sites p) := by
  induction sites with
  | nil => exact h
  | cons _ _ ih => exact ih

theorem errorOrder_rangeFrom {α : Type} (i n : Nat)
    (step : Nat → α → (α → Prog) → Prog) (s : α) (k : α → Prog)
    (h : ∀ j a next, (∀ v, ErrorOrder (next v)) → ErrorOrder (step j a next))
    (hk : ∀ v, ErrorOrder (k v)) :
    ErrorOrder (RangeTransfer.programFrom i n step s k) := by
  induction n generalizing i s with
  | zero => exact hk s
  | succ n ih => exact h i s _ fun v => ih (i + 1) v

theorem errorOrder_range {α : Type} (n : Nat)
    (step : Nat → α → (α → Prog) → Prog) (s : α) (k : α → Prog)
    (h : ∀ j a next, (∀ v, ErrorOrder (next v)) → ErrorOrder (step j a next))
    (hk : ∀ v, ErrorOrder (k v)) :
    ErrorOrder (RangeTransfer.program n step s k) :=
  errorOrder_rangeFrom 0 n step s k h hk

theorem thenProg_calls {p q : Prog} (hp : p.Calls []) (hq : q.Calls []) :
    (p.thenProg q).Calls [] := by
  induction p with
  | done => exact hq
  | setRegs g fp k ih => cases hp with | setRegs hk => exact .setRegs (ih hk)
  | bump s k ih => cases hp with | bump hk => exact .bump (ih hk)
  | skip fs k ih => cases hp with | skip hk => exact .skip (ih hk)
  | peek f k ih => cases hp with | peek hk => exact .peek fun v => ih v (hk v)
  | choose s d k ih => cases hp with | choose hk => exact .choose fun v => ih v (hk v)
  | test c t e iht ihe => cases hp with | test ht he => exact .test (iht ht) (ihe he)
  | call c k _ => cases hp with | call hm _ => simp at hm
  | raise _ => exact .raise

theorem thenProg_raises {p q : Prog} (hp : p.Raises []) (hq : q.Raises []) :
    (p.thenProg q).Raises [] := by
  induction p with
  | done => exact hq
  | setRegs g fp k ih => cases hp with | setRegs hk => exact .setRegs (ih hk)
  | bump s k ih => cases hp with | bump hk => exact .bump (ih hk)
  | skip fs k ih => cases hp with | skip hk => exact .skip (ih hk)
  | peek f k ih => cases hp with | peek hk => exact .peek fun v => ih v (hk v)
  | choose s d k ih => cases hp with | choose hk => exact .choose fun v => ih v (hk v)
  | test c t e iht ihe => cases hp with | test ht he => exact .test (iht ht) (ihe he)
  | call c k ih => cases hp with | call hk => exact .call fun v => ih v (hk v)
  | raise _ => cases hp with | raise hm => simp at hm

theorem errorOrder_of_calls_raises {p : Prog} (hc : p.Calls []) (hr : p.Raises []) :
    ErrorOrder p := by
  induction p with
  | done => trivial
  | setRegs g fp k _ => cases hc with | setRegs hck => cases hr with | setRegs hrk =>
      exact .inr ⟨hck, hrk⟩
  | bump s k ih => cases hc with | bump hck => cases hr with | bump hrk => exact ih hck hrk
  | skip fs k ih => cases hc with | skip hck => cases hr with | skip hrk => exact ih hck hrk
  | peek f k ih => cases hc with | peek hck => cases hr with | peek hrk =>
      exact fun v => ih v (hck v) (hrk v)
  | choose s d k ih => cases hc with | choose hck => cases hr with | choose hrk =>
      exact fun v => ih v (hck v) (hrk v)
  | test c t e iht ihe => cases hc with | test hct hce => cases hr with | test hrt hre =>
      exact ⟨iht hct hrt, ihe hce hre⟩
  | call c k _ => cases hc with | call hm _ => simp at hm
  | raise _ => trivial

theorem speSIMDFPTail_quiet : speSIMDFPTail.Calls [] ∧ speSIMDFPTail.Raises [] :=
  ⟨.test (.setRegs .done) .done, .test (.setRegs .done) .done⟩

theorem writeBaseProg_quiet (rn : BitVec 5) (v : BitVec 64) :
    (writeBaseProg rn v).Calls [] ∧ (writeBaseProg rn v).Raises [] := by
  unfold writeBaseProg
  split <;> exact ⟨.setRegs .done, .setRegs .done⟩

theorem postProg_quiet (rn rm : BitVec 5) (addr stride : BitVec 64) :
    (postProg rn rm addr stride).Calls [] ∧ (postProg rn rm addr stride).Raises [] := by
  unfold postProg
  split
  · exact writeBaseProg_quiet rn (addr + stride)
  · exact ⟨.peek fun _ => (writeBaseProg_quiet _ _).1,
           .peek fun _ => (writeBaseProg_quiet _ _).2⟩

theorem structureExitProg_quiet (rn : BitVec 5) (post : Option (BitVec 5))
    (addr stride : BitVec 64) :
    (structureExitProg rn post addr stride).Calls [] ∧
    (structureExitProg rn post addr stride).Raises [] := by
  cases post with
  | none => exact speSIMDFPTail_quiet
  | some rm =>
    exact ⟨thenProg_calls speSIMDFPTail_quiet.1 (postProg_quiet rn rm addr stride).1,
           thenProg_raises speSIMDFPTail_quiet.2 (postProg_quiet rn rm addr stride).2⟩

theorem errorOrder_structureExitProg (rn : BitVec 5) (post : Option (BitVec 5))
    (addr stride : BitVec 64) :
    ErrorOrder (structureExitProg rn post addr stride) :=
  errorOrder_of_calls_raises (structureExitProg_quiet rn post addr stride).1
    (structureExitProg_quiet rn post addr stride).2

theorem errorOrder_storeStructureLane (sz : StructureSize) (e : Nat) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) {k : Prog} (h : ErrorOrder k) :
    ErrorOrder (storeStructureLane sz e rt addr acc k) :=
  fun _ => .inl ⟨fun _ => id, fun _ => h⟩

end IsaWitness.Cycle.Proof.User.Lanes
