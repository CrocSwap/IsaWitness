/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.LongReduce.Defs
public import IsaWitness.Std.Kit.UserView.SimdEffectsAuto

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic.SaturatingResult

def clip (w : Nat) (unsigned : Bool) (x : Int) : BitVec w × Bool :=
  let limit : Int := (2 : Int) ^ (if unsigned then (w : Int) else (w : Int) - 1)
  let lower := if unsigned then 0 else -limit
  let upper := limit - 1
  if upper < x then (lowBits w upper, true)
  else if x < lower then (lowBits w lower, true)
  else (lowBits w x, false)

def bareSites (unsigned : Bool) : List Nat :=
  if unsigned then [823, 824] else [821, 822]

def satSites (unsigned : Bool) : List Nat := [825, 826] ++ bareSites unsigned

def roundRight (x : Int) (width : Nat) (rounding : Bool) : Int :=
  let adjusted := if rounding then x + Int.shiftl 1 (Sail.Int.toNatChecked ((width : Int) - 1)) else x
  Int.shiftr adjusted (Sail.Int.toNatChecked (width : Int))

def setQC (r : Regs) : Regs :=
  { r with FPSR := Sail.BitVec.updateSubrange r.FPSR 27 27 1#1 }

def mark (sat : Bool) (s : State) : State :=
  if sat then { s with regs := setQC s.regs } else s

namespace LaneShape

end LaneShape

def reads : List Loc := .field .FPSR :: VectorResult.reads

def ResultEquation {w : Nat} (model : SailM Unit) (sites : List Nat) (dst : Fin 32)
    (value : Regs → BitVec w × Bool) : Prop :=
  ∀ s : State, model s =
    match AArch64_CheckFPAdvSIMDEnabled () s with
    | .ok _ t =>
        let result := value t.regs
        V_set dst.val w result.1 (mark result.2 (BtiStep.bumpsState sites t))
    | .error e t => .error e t

end IsaWitness.Std.Forms.VectorArithmetic.SaturatingResult
