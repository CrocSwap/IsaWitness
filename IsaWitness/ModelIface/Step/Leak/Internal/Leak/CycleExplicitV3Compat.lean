/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.NonDataReadBytesV3
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.SveDataEvent

import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak
open IsaWitness.Std.Translate
set_option autoImplicit false

theorem isExplicitV3_explicit (ek : Explicit_access_kind) :
    isExplicitV3 (.AK_explicit ek) = true := by rfl

theorem isExplicitV3_asimd (sv : Bool) :
    isExplicitV3 (.AK_arch (.SAcc_ASIMD sv)) = true := by rfl

theorem isExplicitV3_ttw :
    isExplicitV3 (.AK_ttw ()) = false := by rfl

theorem isExplicitV3_ifetch :
    isExplicitV3 (.AK_ifetch ()) = false := by rfl


theorem nonDataReadBytesV3_nil : nonDataReadBytesV3 [] = [] := by rfl

theorem nonDataReadBytesV3_append (l1 l2 : List Event) :
    nonDataReadBytesV3 (l1 ++ l2) = nonDataReadBytesV3 l1 ++ nonDataReadBytesV3 l2 := by
  simp [nonDataReadBytesV3, List.flatMap_append]

theorem dataVATraceV3_nil : dataVATraceV3 [] = [] := by rfl

theorem dataVATraceV3_append (l1 l2 : List Event) :
    dataVATraceV3 (l1 ++ l2) = dataVATraceV3 l1 ++ dataVATraceV3 l2 := by
  simp [dataVATraceV3, List.filterMap_append]

theorem dataVATraceV3_memRead_explicit (pa n : Nat) (va : Option Nat)
    (ek : Explicit_access_kind) (tag : Bool) :
    dataVATraceV3 [.memRead pa n va (.AK_explicit ek) tag] = [(va, n, false)] := by rfl

theorem dataVATraceV3_memWrite_explicit (pa n : Nat) (va : Option Nat)
    (ek : Explicit_access_kind) (v : Option (BitVec (8 * n))) (tag : Bool) :
    dataVATraceV3 [.memWrite pa n va (.AK_explicit ek) v tag] = [(va, n, true)] := by rfl

theorem dataVATraceV3_memRead_asimd (pa n : Nat) (va : Option Nat) (sv tag : Bool) :
    dataVATraceV3 [.memRead pa n va (.AK_arch (.SAcc_ASIMD sv)) tag] = [(va, n, false)] := by rfl

theorem dataVATraceV3_memWrite_asimd (pa n : Nat) (va : Option Nat) (sv : Bool)
    (v : Option (BitVec (8 * n))) (tag : Bool) :
    dataVATraceV3 [.memWrite pa n va (.AK_arch (.SAcc_ASIMD sv)) v tag] = [(va, n, true)] := by rfl

theorem nonDataReadBytesV3_memRead_asimd (pa n : Nat) (va : Option Nat) (sv tag : Bool) :
    nonDataReadBytesV3 [.memRead pa n va (.AK_arch (.SAcc_ASIMD sv)) tag] = [] := by rfl

theorem isExplicitV3_sve (sv : Bool) :
    isExplicitV3 (.AK_arch (.SAcc_SVE sv)) = true := rfl

theorem dataVATraceV3_memRead_sve (pa n : Nat) (va : Option Nat) (sv tag : Bool) :
    dataVATraceV3 [.memRead pa n va (.AK_arch (.SAcc_SVE sv)) tag] = [(va, n, false)] := rfl

theorem dataVATraceV3_memWrite_sve (pa n : Nat) (va : Option Nat) (sv : Bool)
    (v : Option (BitVec (8 * n))) (tag : Bool) :
    dataVATraceV3 [.memWrite pa n va (.AK_arch (.SAcc_SVE sv)) v tag] = [(va, n, true)] := rfl

theorem nonDataReadBytesV3_memRead_sve (pa n : Nat) (va : Option Nat) (sv tag : Bool) :
    nonDataReadBytesV3 [.memRead pa n va (.AK_arch (.SAcc_SVE sv)) tag] = [] := rfl

theorem dataVATraceV3_walk_fetch (pa n : Nat) (va : Option Nat) (tag : Bool) :
    dataVATraceV3 [.memRead pa n va (.AK_ifetch ()) tag, .memRead pa n va (.AK_ttw ()) tag,
      .memWrite pa n va (.AK_ttw ()) none tag] = [] := rfl

private theorem single_compat (e : Event) (h : sveDataEvent e = false) :
    dataVATraceV3 [e] = dataVATraceV2 [e] ∧ nonDataReadBytesV3 [e] = nonDataReadBytesV2 [e] := by
  cases e with
  | memRead _ _ _ k _ | memWrite _ _ _ k _ _ =>
    cases k with
    | AK_arch a => cases a <;> first | exact ⟨rfl, rfl⟩ | contradiction
    | _ => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem projectionsV3_eq_V2 {es : List Event} (h : ∀ e ∈ es, sveDataEvent e = false) :
    dataVATraceV3 es = dataVATraceV2 es ∧ nonDataReadBytesV3 es = nonDataReadBytesV2 es := by
  induction es with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨x, y⟩ := single_compat e (h e (by simp))
    obtain ⟨a, b⟩ := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    change dataVATraceV3 ([e] ++ es) = dataVATraceV2 ([e] ++ es) ∧
      nonDataReadBytesV3 ([e] ++ es) = nonDataReadBytesV2 ([e] ++ es)
    rw [dataVATraceV3_append, dataVATraceV2_append, nonDataReadBytesV3_append,
      nonDataReadBytesV2_append, x, y, a, b]
    exact ⟨rfl, rfl⟩

end IsaWitness.Std.Leak
end
