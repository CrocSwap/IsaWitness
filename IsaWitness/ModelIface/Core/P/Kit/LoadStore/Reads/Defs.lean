/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.P.Model.Agree

@[expose] public section

/-! # LOAD/STORE kit: what the load/store programs read

`ldstReads`: the general registers, the BTI reads, and the system state the EL0 access descriptor (security
state, MPAM), the SP alignment check (SCTLR of the EL0 regime) and the SPE tail read. `SysEq` collects the
equalities two register files agreeing on `ldstReads` give, and `ldst_agree` proves a function of the
registers takes equal values on them. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.Mem
open IsaWitness.Std
open IsaWitness.Std.Forms.AddSubShift (writeX64 set_after)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section





end
end IsaWitness.Std.LdstKit
