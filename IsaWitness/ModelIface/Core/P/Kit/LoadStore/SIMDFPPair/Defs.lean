/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPLoad

@[expose] public noncomputable section

/-! Exact shared setup and addressing of the SIMD/FP pair forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit




namespace VectorPairAddressing







end VectorPairAddressing

noncomputable def discardVectorDraws : List (Nat × Nat) → SailM Unit
  | [] => pure ()
  | (site, bits) :: rest => do
    let _ ← undefined_bitvector_at (← occLabel site) bits
    discardVectorDraws rest


noncomputable def pairPrefixModel (mode : VectorPairAddressing) (size : VectorPairSize) (op : MemOp)
    (rn : BitVec 5)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) : SailM Unit := do
  CheckFPEnabled64 ()
  discardVectorDraws (mode.draws size)
  let acc ← CreateAccDescASIMD op mode.nonTemp (mode.writeback || rn.toNat != 31)
  vectorBaseModel rn >>= m acc


end IsaWitness.Std.LdstKit
