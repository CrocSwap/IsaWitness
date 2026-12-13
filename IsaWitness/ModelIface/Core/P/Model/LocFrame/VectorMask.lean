/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.VectorSet

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace IsaWitness.Std

/-- Copying `vlow j` back into a vector whose entry `j` is unchanged. -/
theorem zv_frame {w n : Nat} (v : Vector (BitVec w) n) (i j : Nat) (hi : i < n) (hj : j < n) (a M :
    BitVec w)
    (h : i ≠ j) :
    (v.set i a hi).set j ((((v.set i a hi)[j]) &&& ~~~M) ||| (v[j] &&& M)) hj = v.set i a hi := by
  have e : (v.set i a hi)[j] = v[j] := by simp [Vector.getElem_set, h]
  rw [e, bv_merge]
  exact vset_frame v i j hi hj a h

end IsaWitness.Std
