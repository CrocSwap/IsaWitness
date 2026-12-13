/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.P.Kit.VectorLanes

@[expose] public noncomputable section

open Sail
set_option autoImplicit false

namespace IsaWitness.Std.VectorHalves

abbrev setLo (v : BitVec 128) (x : BitVec 64) : BitVec 128 := Sail.BitVec.updateSubrange v 63 0 x
abbrev setHi (v : BitVec 128) (x : BitVec 64) : BitVec 128 := Sail.BitVec.updateSubrange v 127 64 x

end IsaWitness.Std.VectorHalves
