/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV2.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.NonDataReadBytesV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.SveDataEvent

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
theorem isExplicitV2_explicit (ek : Explicit_access_kind) :
    isExplicitV2 (.AK_explicit ek) = true := by rfl

theorem isExplicitV2_asimd (sv : Bool) :
    isExplicitV2 (.AK_arch (.SAcc_ASIMD sv)) = true := by rfl

theorem isExplicitV2_ttw :
    isExplicitV2 (.AK_ttw ()) = false := by rfl

theorem isExplicitV2_ifetch :
    isExplicitV2 (.AK_ifetch ()) = false := by rfl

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
end IsaWitness.Std.Leak
