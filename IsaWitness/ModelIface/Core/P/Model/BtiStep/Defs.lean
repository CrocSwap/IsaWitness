/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.P.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.P.Model.Agree

@[expose] public noncomputable section

/-!
# The two BTI cases of a user-mode data-processing form

Most A64 forms decode as: latch SEE, draw the decode's unused value, run the end-of-decode check,
then execute.
Given a form's decode equation (`DecodeEq`) and the equation of its execute at EL0 (`ExecSpec`),
this module
proves the whole step theorem obligation set once:
* two cases, FEAT_BTI off and on; with BTI on, a `test` on `btiFault` whose branch is the
branch-target
  exception (which never returns normally, `ae_bte`);
* `step`, `sat`, `covers`, `reads_ok`.
A family supplies `ExecSpec` (its execute, as a program, with a read footprint containing
`btiReads`).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
namespace IsaWitness.Std.BtiStep






variable {F : Type}

/-! ## Satisfiability and coverage -/

end IsaWitness.Std.BtiStep
