/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPLoad

@[expose] public section

/-! Exact shared setup and addressing of the SIMD/FP pair forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

inductive VectorPairSize where
  | single | double | quad

def VectorPairSize.transfer : VectorPairSize → VectorTransferSize
  | .single => .single
  | .double => .double
  | .quad => .quad

inductive VectorPairAddressing where
  | nonTemporal | offset | preIndexed | postIndexed

namespace VectorPairAddressing

def nonTemp : VectorPairAddressing → Bool
  | .nonTemporal => true
  | _ => false

def writeback : VectorPairAddressing → Bool
  | .preIndexed | .postIndexed => true
  | _ => false

def postIndex : VectorPairAddressing → Bool
  | .postIndexed => true
  | _ => false

def accessAddress (mode : VectorPairAddressing) (base offset : BitVec 64) : BitVec 64 :=
  if mode.postIndex then base else base + offset

def sites (mode : VectorPairAddressing) : List Nat :=
  if mode.nonTemp then [4450, 4451, 4452] else [4453, 4454, 4455]

def draws (mode : VectorPairAddressing) (size : VectorPairSize) : List (Nat × Nat) :=
  mode.sites.zip [64, size.transfer.bits, size.transfer.bits]

end VectorPairAddressing

noncomputable def discardVectorDraws : List (Nat × Nat) → SailM Unit
  | [] => pure ()
  | (site, bits) :: rest => do
    let _ ← undefined_bitvector_at (← occLabel site) bits
    discardVectorDraws rest

def pairPrefix (mode : VectorPairAddressing) (op : MemOp) (rn : BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog) : Prog :=
  checkFpen (BtiStep.bumps mode.sites <|
    accASIMDProg op mode.nonTemp (mode.writeback || rn.toNat != 31) (fun acc => baseProg rn (k acc)))

noncomputable def pairPrefixModel (mode : VectorPairAddressing) (size : VectorPairSize) (op : MemOp) (rn : BitVec 5)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) : SailM Unit := do
  CheckFPEnabled64 ()
  discardVectorDraws (mode.draws size)
  let acc ← CreateAccDescASIMD op mode.nonTemp (mode.writeback || rn.toNat != 31)
  vectorBaseModel rn >>= m acc

noncomputable def frozenVectorPair (mode : VectorPairAddressing) (size : VectorPairSize) (op : MemOp)
    (rn : BitVec 5) (rt rt2 : Fin 32) (offset : BitVec 64) (unknown : Bool) : SailM Unit :=
  let execute := if mode.nonTemp then execute_aarch64_instrs_memory_pair_simdfp_no_alloc
    else execute_aarch64_instrs_memory_pair_simdfp_post_idx
  execute size.transfer.bits op rn.toNat mode.nonTemp offset mode.postIndex unknown rt.val rt2.val
    (mode.writeback || rn.toNat != 31) mode.writeback

end IsaWitness.Std.LdstKit
