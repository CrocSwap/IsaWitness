/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.Parts.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.Parts.Defs
public import IsaWitness.Std.Forms.VectorArithmetic.PairSpec

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdReg IsaWitness.Std.Forms.VectorLogical
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorArithmetic.Parts

theorem read_run (high : Bool) (n : Fin 32) (s : State) :
    Vpart_read n.val high.toNat 64 s = .ok (read high n s.regs) s := by
  have range : (((n.val : Int) ≥b 0) && ((n.val : Int) ≤b 31)) = true := by
    have hn := n.isLt
    simp <;> omega
  cases high <;>
    simp (config := {decide := true}) only [Vpart_read, read, ArmFull.assert, PreSail.assert,
      range, readV_run n 64 (dataSize_legal false), readV_run n 128 (dataSize_legal true), Bind.bind, EStateM.bind,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, Bool.toNat,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] <;> rfl

theorem write_run (high : Bool) (d : Fin 32) (value : BitVec 64) (s : State) :
    Vpart_set d.val high.toNat 64 value s =
      V_set d.val (dataSize high) (write high d value s.regs) s := by
  have range : (((d.val : Int) ≥b 0) && ((d.val : Int) ≤b 31)) = true := by
    have hd := d.isLt
    simp <;> omega
  have self : Sail.BitVec.extractLsb value 63 0 = value :=
    BitVec.extractLsb'_eq_self
  cases high <;>
    simp (config := {decide := true}) only [Vpart_set, write, dataSize, ArmFull.assert, PreSail.assert,
      range, self, readV_run d 64 (dataSize_legal false), Bind.bind, EStateM.bind, Sail.BitVec.castWidth_eq,
      Bool.toNat, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] <;> rfl

end IsaWitness.Std.Forms.VectorArithmetic.Parts
