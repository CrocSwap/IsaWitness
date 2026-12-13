/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Census.C27bSelect` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Census
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std
set_option autoImplicit false
def count (hit : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if hit start then 1 else 0) + count hit (start + 1) n

def countStep (hit : Int → Bool) (i a : Int) : SailME Int (ForInStep Int) :=
  pure (.yield (if hit i then a + 1 else a))

def selectStep (hit : Int → Bool) (i rank : Int) : SailME Int (ForInStep Int) :=
  if hit i then
    if rank == 0 then SailME.throw i else pure (.yield (rank - 1))
  else pure (.yield rank)

def hitMask (allowed : BitVec 256) (i : Int) : Bool :=
  BitVec.access allowed (Sail.Int.toNatChecked i) == 1#1

def modelSelectStep (hit : Int → Bool) (i rank : Int) : SailME Int (ForInStep Int) := do
  if hit i then
    let next ← if rank == 0 then do
        SailME.throw i
        pure rank
      else pure (rank - 1)
    pure (.yield next)
  else
    let next ← pure rank
    pure (.yield next)

def modelSelector (allowed : BitVec 256) : SailME Int Int := do
  let size ← do
    let count := 0
    let count ← forIn (RangeFold.bounds 256) count (countStep (hitMask allowed))
    pure count
  ArmFull.assert (decide (1 ≤ size)) "sail-inputs/27-armcert_c27b.sail:70.21-70.22"
  let rank ← do
    (fun n => Sail.Int.toNatChecked n) <$> undefined_range_at (← occLabel 541) 0 (size - 1)
  let _ ← do
    let residual ← forIn (RangeFold.bounds 256) (rank : Int) (modelSelectStep (hitMask allowed))
    pure residual
  ArmFull.Functions.Unreachable ()
  pure 0

end IsaWitness.Std.Census
