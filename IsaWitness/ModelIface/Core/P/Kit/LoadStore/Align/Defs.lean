/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.P.Base.Regs.SP
public import IsaWitness.ModelIface.Core.P.Model.AlwaysErr

@[expose] public section

/-! # LOAD/STORE kit: the SP alignment check at EL0

`S1TranslationRegime EL0` as a value and a draw-site list (`regime0`, `regime0Sites`),
`SCTLR_read__1` at EL0
(`sctlr0`, one more draw at 667), and `CheckSPAlignment` as a program (`spCheckProg`), with run
lemmas. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section







end
end IsaWitness.Std.LdstKit
