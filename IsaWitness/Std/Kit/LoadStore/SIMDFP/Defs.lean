/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.Single
public import IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.Std.Kit.SimdVectorStore

@[expose] public section

/-! Shared SIMD/FP transfer register effects and the statistical profiling tail. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

def speSIMDFP (r : Regs) : Regs :=
  let sample := Register.SPESampleSubclass.get r
  let r := speGPR r
  Register.SPESampleSubclass.set (Sail.BitVec.updateSubrange sample 7 1 0b0000010#7) r

inductive VectorTransferSize where
  | byte | half | single | double | quad

namespace VectorTransferSize

def scale : VectorTransferSize → Nat
  | .byte => 0
  | .half => 1
  | .single => 2
  | .double => 3
  | .quad => 4

def bytes (size : VectorTransferSize) : Nat := 2 ^ size.scale
abbrev bits (size : VectorTransferSize) : Nat := size.bytes * 8

end VectorTransferSize

noncomputable def vectorBaseModel (rn : BitVec 5) : SailM (BitVec 64) := do
  if rn.toNat = 31 then
    CheckSPAlignment ()
    SP_read ()
  else
    X_read rn.toNat 64

def storeVectorThen (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (k : Prog) : Prog :=
  .peek (SimdReg.readV rt size.bits) fun v =>
  .call (fun _ => .mem (.write address size.bytes acc v)) fun _ => k

def vectorMemoryBaseProg (first second : Nat) (op : MemOp) (rn : BitVec 5) (tagchecked : Bool)
    (adjust : AccessDescriptor → AccessDescriptor) (k : AccessDescriptor → BitVec 64 → Prog) : Prog :=
  .bump first (.bump second (accASIMDProg op false tagchecked (fun acc => baseProg rn (k (adjust acc)))))

noncomputable def vectorMemoryBaseModel (size : VectorTransferSize) (first second : Nat) (op : MemOp)
    (rn : BitVec 5) (tagchecked : Bool) (adjust : AccessDescriptor → AccessDescriptor)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) : SailM Unit := do
  let _ ← undefined_bitvector_at (← occLabel first) 64
  let _ ← undefined_bitvector_at (← occLabel second) (Sail.Int.toNatChecked (size.bits : Int))
  let acc ← asimdDescriptorModel op false tagchecked adjust
  vectorBaseModel rn >>= m acc

def vectorImmediatePrefix (first second : Nat) (load : MemOp) (rn : BitVec 5) (tagchecked : Bool)
    (k : AccessDescriptor → BitVec 64 → Prog) : Prog :=
  checkFpen (vectorMemoryBaseProg first second load rn tagchecked id k)

noncomputable def vectorImmediatePrefixModel (size : VectorTransferSize) (first second : Nat)
    (load : MemOp) (rn : BitVec 5) (tagchecked : Bool)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) : SailM Unit := do
  CheckFPEnabled64 ()
  vectorMemoryBaseModel size first second load rn tagchecked id m

abbrev vectorUnsignedPrefix (load : MemOp) (rn : BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog) : Prog :=
  vectorImmediatePrefix 4460 4461 load rn (rn.toNat != 31) k

noncomputable abbrev vectorUnsignedPrefixModel (size : VectorTransferSize) (load : MemOp) (rn : BitVec 5)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) : SailM Unit :=
  vectorImmediatePrefixModel size 4460 4461 load rn (rn.toNat != 31) m

end IsaWitness.Std.LdstKit
