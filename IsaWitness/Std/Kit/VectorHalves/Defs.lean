/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.VectorLanes

@[expose] public section

open Sail
set_option autoImplicit false

namespace IsaWitness.Std.VectorHalves

abbrev setLo (v : BitVec 128) (x : BitVec 64) : BitVec 128 := Sail.BitVec.updateSubrange v 63 0 x
abbrev setHi (v : BitVec 128) (x : BitVec 64) : BitVec 128 := Sail.BitVec.updateSubrange v 127 64 x
abbrev lo (v : BitVec 128) : BitVec 64 := Sail.BitVec.extractLsb v 63 0
abbrev hi (v : BitVec 128) : BitVec 64 := Sail.BitVec.extractLsb v 127 64

end IsaWitness.Std.VectorHalves
