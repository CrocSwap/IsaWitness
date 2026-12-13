/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.VectorLanes.Defs
import IsaWitness.ModelIface.Core.P.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode

public noncomputable section

-- CORE: Bounds make the model rotations and lane projections total pure bitvector operations.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.VectorLanes

theorem rotateLeft_run {w : Nat} (x : BitVec w) (amount : Nat) (h : amount ≤ w) (s : State) :
    ROL x amount s = .ok (rotateLeft x amount) s := by
  have hi : (0 : Int) ≤ (amount : Int) := by omega
  have hw : (amount : Int) ≤ (w : Int) := by omega
  simp [ROL, rotateLeft, ArmFull.assert, PreSail.assert, Sail.BitVec.length, hi, hw, bind,
    EStateM.bind, pure, EStateM.pure, Sail.BitVec.castWidth_eq]

theorem element_run {w : Nat} (x : BitVec w) (lane size : Nat) (h : (lane + 1) * size ≤ w) (s :
    State) :
    Elem_read x lane size s = .ok (element x lane size) s := by
  have sizeBound : ((lane : Int) + 1) * size ≤ w := by exact_mod_cast h
  simp [Elem_read, element, Sail.BitVec.length, sizeBound, ArmFull.assert, PreSail.assert,
    bind, EStateM.bind, pure, EStateM.pure]

theorem insert_run {w : Nat} (x : BitVec w) (lane size : Nat) (value : BitVec size)
    (h : (lane + 1) * size ≤ w) (s : State) :
    Elem_set x lane size value s = .ok (insert x lane size value) s := by
  have nonneg : 0 ≤ (lane : Int) := by omega
  have sizeBound : ((lane : Int) + 1) * size ≤ w := by exact_mod_cast h
  simp [Elem_set, insert, Sail.BitVec.length, nonneg, sizeBound, ArmFull.assert, PreSail.assert,
    bind, EStateM.bind, pure, EStateM.pure, Sail.BitVec.castWidth_eq]

end IsaWitness.Std.VectorLanes
