/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import ArmFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.Arch.Interface.Translate.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Memory.Defs.Atomic` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Mem.Store.Atomic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option autoImplicit false
/-- The read-write descriptor produced by the EL0 LSE atomic builder. -/
structure AtomicAcc (acc : AccessDescriptor) : Prop where
  gpr : acc.acctype = .AccessType_GPR
  read : acc.read = true
  write : acc.write = true
  atomic : acc.atomicop = true
  plain : acc.exclusive = false ∧ acc.rcw = false

/-- Given the loaded word, the proposed new word and whether the compare failed. -/
def result {bits : Nat} (op : MemAtomicOp) (old compare operand : BitVec bits) :
    Bool × BitVec bits :=
  match op with
  | .MemAtomicOp_ADD => (false, old + operand)
  | .MemAtomicOp_BIC => (false, old &&& (Complement.complement operand))
  | .MemAtomicOp_EOR => (false, old ^^^ operand)
  | .MemAtomicOp_ORR => (false, old ||| operand)
  | .MemAtomicOp_SMAX =>
    (false, Sail.BitVec.castWidth (integer_subrange (max old.toInt operand.toInt) ((bits : Int) - 1)
        0))
  | .MemAtomicOp_SMIN =>
    (false, Sail.BitVec.castWidth (integer_subrange (min old.toInt operand.toInt) ((bits : Int) - 1)
        0))
  | .MemAtomicOp_UMAX =>
    (false, Sail.BitVec.castWidth (integer_subrange (max old.toNat operand.toNat) ((bits : Int) - 1)
        0))
  | .MemAtomicOp_UMIN =>
    (false, Sail.BitVec.castWidth (integer_subrange (min old.toNat operand.toNat) ((bits : Int) - 1)
        0))
  | .MemAtomicOp_SWP => (false, operand)
  | .MemAtomicOp_CAS | .MemAtomicOp_GCSSS1 => (compare != old, operand)

/-- Shape of a successful chunk in ordinary memory after one translation. -/
def DataChunk (m : Std.ExtHashMap Nat (BitVec 8)) (pa n : Nat) : Prop :=
  (∀ i < n, isMMIO (pa + i) = false) ∧
  (∀ i < n, ∃ byte, m.get? (pa + i) = some byte)

end IsaWitness.Std.Mem.Store.Atomic
