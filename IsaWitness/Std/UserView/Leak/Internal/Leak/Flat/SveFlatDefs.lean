/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.Arch.Memory.Defs.DataLoadAccV2
public import IsaWitness.Std.Arch.Memory.Defs.DataStoreAccV2
public import IsaWitness.Std.Kit.Translate.Internal.SveScope
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

/-- The extra branch covers only ordinary EL0 SVE byte transfers. -/
def SveByteCall : {α : Type} → Mem.Call α → Prop
  | _, .read _ n acc => n = 1 ∧ acc.el = EL0 ∧ acc.acctype = .AccessType_SVE
  | _, .write _ n acc _ => n = 1 ∧ acc.el = EL0 ∧ acc.acctype = .AccessType_SVE
  | _, _ => False

def MemV1S {α : Type} (c : Mem.Call α) : Prop := MemV1 c ∨ SveByteCall c

def ReadReadyS (s : State) (va : BitVec 64) (acc : AccessDescriptor) : Prop :=
  ∃ (C : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScopeV2 s va acc C ∧ Mem.Store.DataLoadAccV2 acc ∧ Mem.Store.MemPremises s ∧
    Mem.Store.readPlan s va 1 = some plan ∧ Mem.Store.PlanOk s va acc 1 plan ∧
    (∀ i < 1, ((Mem.Store.planUpd C.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome) ∧
    runVal (BigEndian acc.acctype) s = some false ∧ va.getLsbD 55 = false

def WriteReadyS (s : State) (va : BitVec 64) (acc : AccessDescriptor) : Prop :=
  ∃ (C : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScopeV2 s va acc C ∧ Mem.Store.DataStoreAccV2 acc ∧ Mem.Store.MemPremises s ∧
    Mem.Store.writePlan s va 1 = some plan ∧ Mem.Store.PlanOk s va acc 1 plan ∧
    runVal (BigEndian acc.acctype) s = some false ∧ va.getLsbD 55 = false

def SveByteReady : {α : Type} → Mem.Call α → State → Prop
  | _, .read va _ acc, s => ReadReadyS s va acc
  | _, .write va _ acc _, s => WriteReadyS s va acc
  | _, _, _ => False

def MemCallReadyS {α : Type} (c : Mem.Call α) (s : State) : Prop :=
  (MemV1 c → MemCallReady c s) ∧ (SveByteCall c → SveByteReady c s)

/-- A27-S retains the lower-half frame and the modulo-2^56 alias condition. -/
def MemCallFlatV1S : Prop :=
  ∀ {α : Type} (c : Mem.Call α), MemV1S c → ∀ (s t : State) (v : α), MemCallReadyS c s →
    El0PAInjOn s (fun va => va.toNat ∈ accVAs true c) → DescDisjoint s →
    c.run s = .ok v t →
    (∀ va ∈ accVAs false c, ∃ b, RealByte s va b) ∧
    ∀ f : Nat → BitVec 8, (∀ va ∈ accVAs false c, RealByte s va (f va)) →
      ∃ f', FlatStep c f v f' ∧ (∀ va ∈ accVAs true c, RealByte t va (f' va)) ∧
        (∀ va : BitVec 64, va.getLsbD 55 = false → (∀ x ∈ accVAs true c, va.toNat % 2 ^ 56 ≠ x % 2 ^ 56) →
          el0ReadByte? t va = el0ReadByte? s va)

end

public theorem sveByteCall_not_v1 {α : Type} {c : Mem.Call α} (h : SveByteCall c) : ¬ MemV1 c := by
  intro old
  cases c with
  | read va n acc =>
    have eq : acc.acctype = .AccessType_SVE := h.2.2
    rcases old.2 with e | e <;> rw [eq] at e <;> contradiction
  | write va n acc v =>
    have eq : acc.acctype = .AccessType_SVE := h.2.2
    rcases old.2.1 with e | e <;> rw [eq] at e <;> contradiction
  | _ => exact False.elim h

public theorem MemCallReadyS.of_v1 {α : Type} {c : Mem.Call α} {s : State}
    (hc : MemV1 c) (h : MemCallReady c s) : MemCallReadyS c s :=
  ⟨fun _ => h, fun hs => False.elim (sveByteCall_not_v1 hs hc)⟩

public theorem MemCallReadyS.of_sve {α : Type} {c : Mem.Call α} {s : State}
    (hc : SveByteCall c) (h : SveByteReady c s) : MemCallReadyS c s :=
  ⟨fun hv => False.elim (sveByteCall_not_v1 hc hv), fun _ => h⟩

end IsaWitness.Std.Leak
