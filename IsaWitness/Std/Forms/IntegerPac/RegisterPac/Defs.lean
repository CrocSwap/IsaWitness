/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.System.PacHint.Defs
public import IsaWitness.Std.Kit.LoadStore.Single

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64 writeX64)
set_option autoImplicit false

namespace IsaWitness.Std.Forms.IntegerPac.RegisterPac

def sourceSP (z : BitVec 1) (n : BitVec 5) : Bool := z == 0#1 && n.toNat == 31

def permitted (s : State) (z : BitVec 1) (n : BitVec 5) : Bool :=
  featureAt s.regs .FEAT_PAuth && (z == 0#1 || n.toNat == 31)

end IsaWitness.Std.Forms.IntegerPac.RegisterPac
end
