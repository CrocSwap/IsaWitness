/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Defs

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.AddSubExtend


def unsigned : ExtendType → Bool
  | .ExtendType_UXTB | .ExtendType_UXTH | .ExtendType_UXTW | .ExtendType_UXTX => true
  | _ => false




def regValue {w : Nat} (ext : ExtendType) (amount : Nat) (v : BitVec w) : BitVec w :=
  if unsigned ext then Sail.BitVec.zeroExtend (seed ext amount v) w else
      sign_extend (seed ext amount v) w

def extendSites : List Nat := [2457, 2458]

end IsaWitness.Std.Forms.AddSubExtend
