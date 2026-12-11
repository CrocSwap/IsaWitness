/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.AddSubShift.Core.Defs
public import IsaWitness.Std.Kit.AddSubShift.Core.Lemmas

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.AddSubShift (readsList readsList_bti writeX64 set_back set_after)
set_option autoImplicit false

namespace IsaWitness.Std.GprResult

@[expose]
def footprint (dst : BitVec 5) : Footprint :=
  if h : dst.toNat < 31 then [.gpr ⟨dst.toNat, h⟩] else []

end IsaWitness.Std.GprResult
