/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDesc
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.MpamEL0

@[expose] public section

-- CORE: the access descriptor of an EL0 general-purpose access, as a program.
/-!
# The access descriptor of an EL0 general-purpose access, as a program (schema v2.4, F2)

At EL0, on a state whose security encoding is valid and that runs in AArch64, `CreateAccDescGPR` is one draw of a
whole `AccessDescriptor` at site 769 (six of its fields stay the draw's, see `Memory/AccDesc`), a register-dependent
list of value-unused draws (`accSites`: the security state and MPAM computations), and a pure record built from the
registers (`accGPR0`). `accGPRProg` is that program in continuation form (`choose`, `skip`, `peek`); its run equals
the model's (`createAccDescGPR_run`, `accGPRProg_run`). The descriptor's kind (`acctype`, `read`, `write`, `acqsc`,
`relsc`, `exclusive`, `atomicop`, ...) is kept field by field, so a memory call sees exactly the model's descriptor.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

noncomputable section







end

end IsaWitness.Std.Mem
