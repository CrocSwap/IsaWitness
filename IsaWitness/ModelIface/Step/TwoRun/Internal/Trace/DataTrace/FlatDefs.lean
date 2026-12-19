/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.UserStorePlan
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CallLogs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemDefs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Flat.FlatLE.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
open FlatLE
def RealByte (s : State) (va : Nat) (b : BitVec 8) : Prop := el0ReadByte? s (BitVec.ofNat 64 va) =
  some b

def leStore (f : Nat → BitVec 8) (va n x : Nat) : Nat → BitVec 8 :=
  fun a => if va ≤ a ∧ a < va + n then BitVec.ofNat 8 (x / 256 ^ (a - va)) else f a

def FlatStep : {α : Type} → Mem.Call α → (Nat → BitVec 8) → α → (Nat → BitVec 8) → Prop
  | _, .read va size _, f, v, f' => v.toNat = leVal f va.toNat size ∧ f' = f
  | _, .readP va size _ _, f, v, f' => v.toNat = leVal f va.toNat size ∧ f' = f
  | _, .write va size _ x, f, _, f' => f' = leStore f va.toNat size x.toNat
  | _, .writeP va size _ _ x, f, _, f' => f' = leStore f va.toNat size x.toNat
  | _, .writePO va size _ _ _ x, f, _, f' => f' = leStore f va.toNat size x.toNat
  | _, .setExclusive _ _, f, _, f' => f' = f
  | _, .exclusivePass _ _, f, _, f' => f' = f
  | _, _, _, _, _ => False

def accVAs (w : Bool) {α : Type} (c : Mem.Call α) : List Nat :=
  (memAccs c).flatMap fun (w', va, n) => if w' == w then (List.range n).map (va.toNat + ·) else []

def ReadReady (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair : Bool) : Prop
  :=
  ∃ (C : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc C ∧ Mem.Store.DataLoadAcc acc ∧ Mem.Store.MemPremises s ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → n = 8 ∨ n = 16) ∧
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C) ∧
    Mem.Store.readPlan s va n = some plan ∧ ArchExport.Mem.Store.PlanOk s va acc n plan ∧
    (∀ i < n, ((Mem.Store.planUpd C.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome) ∧
    runVal (BigEndian acc.acctype) s = some false ∧
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → Mem.Store.isAligned va n = true) ∧
    va.toNat + n ≤ 2 ^ 64 ∧ va.getLsbD 55 = false

def WriteReady (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair hi : Bool) :
  Prop :=
  ∃ (C : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc C ∧ ArchExport.Mem.Store.DataStoreAcc acc ∧ Mem.Store.MemPremises s ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → (n = 8 ∨ n = 16) ∧ hi = false) ∧
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C) ∧
    ArchExport.Mem.Store.writePlan s va n = some plan ∧
    ArchExport.Mem.Store.PlanOk s va acc n plan ∧
    runVal (BigEndian acc.acctype) s = some false ∧
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → Mem.Store.isAligned va n = true) ∧
    va.toNat + n ≤ 2 ^ 64 ∧ va.getLsbD 55 = false

end IsaWitness.Std.Leak
