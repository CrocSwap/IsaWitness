/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgs
public import IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
public import IsaWitness.Std.Kit.Translate.Internal.SveScope
public import IsaWitness.Std.Arch.Memory.Defs.DataLoadAccV2
public import IsaWitness.Std.Arch.Memory.Defs.StoreAccV2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

public section
/-- `MemReadPremise`'s in-quantity disjunct over `InScopeV2` / `DataLoadAccV2`. -/
@[expose] def MemReadQuantityV2 (u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) :
    Prop :=
  ∃ c : Translate.Cfg,
    Translate.InScopeV2 u va acc c ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    Mem.Store.DataLoadAccV2 acc ∧
    (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
    Mem.Store.inQuantity16 va n ∧
    Mem.Store.MemPremises u ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome)

/-- Call-site arguments for `Mem.Call.read`, V2: `MemReadPremise`, or its in-quantity disjunct over the V2 kinds. -/
@[expose] def MemReadPremiseV2 (u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) :
    Prop :=
  MemReadPremise u va n acc ∨ MemReadQuantityV2 u va n acc

/-- `MemWritePremise`'s in-quantity disjunct over `InScopeV2` / `StoreAccV2`. -/
@[expose] def MemWriteQuantityV2 (u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (v : BitVec (n * 8)) : Prop :=
  ∃ c : Translate.Cfg,
    Translate.InScopeV2 u va acc c ∧ Mem.Store.StoreAccV2 acc ∧ Mem.Store.MemPremises u ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ Mem.Store.inQuantity16 va n ∧
    Translate.runVal (BigEndian acc.acctype) u = some false ∧
    (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
    (∀ t, Mem_set va n acc v u = .ok () t → t.tags = u.tags)

/-- Call-site arguments for `Mem.Call.write`, V2: `MemWritePremise`, or its in-quantity disjunct over the V2 kinds. -/
@[expose] def MemWritePremiseV2 (u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (v : BitVec (n * 8)) : Prop :=
  MemWritePremise u va n acc v ∨ MemWriteQuantityV2 u va n acc v

end
end IsaWitness.Std.Cycle.Proof
