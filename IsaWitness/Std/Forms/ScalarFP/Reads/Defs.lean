/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Execution
public import IsaWitness.Std.Kit.VectorResult

public section

/-! Register dependencies shared by the scalar FP instruction forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

@[expose] def reads : List Loc := .field .FPCR :: .field .FPSR :: VectorResult.reads

end IsaWitness.Std.Forms.ScalarFP
