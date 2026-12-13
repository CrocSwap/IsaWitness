/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Memory.Defs.StoreStmt` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Mem
/-- The model's little-endian store of `v` at `pa` (`ConcurrencyInterfaceV1.writeBytes`, as a map
  update). -/
def storeBytes {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) (v : BitVec (8 * n)) :
    Std.ExtHashMap Nat (BitVec 8) :=
  (List.ofFn fun i : Fin n => (pa + i.val, v.extractLsb' (8 * i.val) 8)).foldl (fun m p =>
      m.insert p.1 p.2) m

/-- The bytes `va .. va+n-1` lie in one naturally aligned 16-byte quantity: the model's own test
(`AllInAlignedQuantity va n 16`, whose body is this comparison after `n ≤ 16`). -/
def inQuantity16 (va : BitVec 64) (n : Nat) : Prop :=
  (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = true

/-- An EL0 general-purpose data store descriptor in scope, as `CreateAccDescGPR` builds it for a
  plain store. -/
structure StoreAcc (acc : AccessDescriptor) : Prop where
  /-- GPR or SIMD&FP data (d2.7); the SIMD 16-byte two-halves branch is excluded per statement. -/
  gpr : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD
  write : acc.write = true
  read : acc.read = false
  plain : acc.exclusive = false ∧ acc.atomicop = false ∧ acc.acqsc = false ∧ acc.acqpc = false ∧
    acc.relsc = false ∧ acc.rcw = false

/-- Natural alignment as the model computes it (`IsAligned va n`). -/
def isAligned (va : BitVec 64) (n : Nat) : Bool := va.toNat % n == 0

/-- Leaf updates that translations of memory `m` under `c` perform: each at an aligned descriptor,
from its current
value, setting AF exactly when the hardware manages it (`c.ha`) and clearing AP[2] only on a DBM
descriptor; at most one
update per descriptor. (A store's plan updates are of this form.) -/
def ValidUpdates (m : PhysMem) (c : Cfg) (us : List LeafUpdate) : Prop :=
  (∀ u ∈ us, u.addr % 8 = 0 ∧ u.old = readDesc m c.ee u.addr ∧
    ∃ db, (db = true → c.dbmWritable u.old.toNat = true) ∧ leafUpdate u.addr u.old c.ha db = some u)
        ∧
  (∀ u ∈ us, ∀ u' ∈ us, u.addr = u'.addr → u = u')

end IsaWitness.Std.Mem.Store
