/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.VectorHalves.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.VectorHalves
open Sail
set_option autoImplicit false
abbrev lo (v : BitVec 128) : BitVec 64 := Sail.BitVec.extractLsb v 63 0

abbrev hi (v : BitVec 128) : BitVec 64 := Sail.BitVec.extractLsb v 127 64

end IsaWitness.Std.VectorHalves
