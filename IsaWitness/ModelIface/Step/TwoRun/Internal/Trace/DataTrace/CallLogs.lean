/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutDefs
public import IsaWitness.ModelIface.Step.ProjStep.Defs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
def atomicCmpFail {k : Nat} (modop : MemAtomicOp) (cmp old : BitVec k) : Bool :=
  match modop with
  | .MemAtomicOp_CAS => cmp != old
  | .MemAtomicOp_GCSSS1 => cmp != old
  | _ => false
def memAccs : {α : Type} → Mem.Call α → List (Bool × BitVec 64 × Nat)
  | _, .read va size _ => [(false, va, size)]
  | _, .readP va size _ _ => [(false, va, size)]
  | _, .write va size _ _ => [(true, va, size)]
  | _, .writeP va size _ _ _ => [(true, va, size)]
  | _, .writePO va size _ _ _ _ => [(true, va, size)]
  | _, _ => []

abbrev AccFnR := ∀ {α : Type}, Regs → Call α → α → List (Bool × BitVec 64 × Nat)
def memAccsR : {α : Type} → Mem.Call α → α → List (Bool × BitVec 64 × Nat)
  | _, @Mem.Call.atomic k va cmp _ acc, v =>
    (false, va, k / 8) :: (if atomicCmpFail acc.modop cmp v then [] else [(true, va, k / 8)])
  | _, c, _ => memAccs c
abbrev WriteFnR := ∀ {α : Type}, Regs → Call α → α → List (BitVec 64 × BitVec 8)
export IsaWitness.Std.ByteLog (byteWrites)

end IsaWitness.Std.Leak
