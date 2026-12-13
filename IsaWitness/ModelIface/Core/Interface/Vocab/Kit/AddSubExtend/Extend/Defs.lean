/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.AddSubExtend.Extend.Defs` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.AddSubExtend
def unsigned : ExtendType → Bool
  | .ExtendType_UXTB | .ExtendType_UXTH | .ExtendType_UXTW | .ExtendType_UXTX => true
  | _ => false
end IsaWitness.Std.Forms.AddSubExtend

namespace IsaWitness.Std.Forms.AddSubExtend
def regValue {w : Nat} (ext : ExtendType) (amount : Nat) (v : BitVec w) : BitVec w :=
  if unsigned ext then Sail.BitVec.zeroExtend (seed ext amount v) w else
      sign_extend (seed ext amount v) w
end IsaWitness.Std.Forms.AddSubExtend

namespace IsaWitness.Std.Forms.AddSubExtend
def extendSites : List Nat := [2457, 2458]
end IsaWitness.Std.Forms.AddSubExtend
