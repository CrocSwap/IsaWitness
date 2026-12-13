/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import ArmFull
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features

@[expose] public noncomputable section

/-!
# Dead draws

The model resolves UNKNOWN values, IMPLEMENTATION DEFINED choices and CONSTRAINED UNPREDICTABLE
picks by drawing from
an oracle: the state's `choiceState`, addressed by per-site occurrence counters `choiceOcc`. A draw
is *dead* for an
output when no oracle can change that output.

* `obs s` is everything in a state except the oracle.
* `OracleVariant s s'`: the two states differ at most in the oracle.
* `DeadDraw m out`: from any two oracle variants, `m` either fails on both or succeeds on both with
equal `out`.
  `out` sees the result value and the final state; `DeadDraw.val` is the value-only form and
  `DeadDraw.obs` the
  form that also fixes the final non-oracle state.

Composition: `DeadDraw.bind` threads a result and non-oracle state that are oracle-independent;
`DeadDraw.bind_oracleOnly` drops a step that touches only the oracle (a draw whose value is unused).
A query whose
result is fixed by the registers is dead for its value (`DeadDraw.regsOnly`). Proofs about whole
model functions use
the lockstep two-run judgement of the Kit, which implies `DeadDraw` for the fields it relates.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std
set_option autoImplicit false








end IsaWitness.Std

