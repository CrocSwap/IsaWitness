/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep
set_option autoImplicit false

namespace IsaWitness.Std.FieldReadyBtiStep

-- CORE: pre-EndOfDecode choice sites can depend on the encoded fields.
variable {F : Type}

@[expose]
def cases (E : ExecSpec F) (see : Int) (sites : F → List Nat) : List (Case F) :=
  [{ ctx := (caseOff E see []).ctx
     prog := fun real _ x => (caseOff E see (sites x)).prog real x },
   { ctx := (caseOn E see []).ctx
     prog := fun real _ x => (caseOn E see (sites x)).prog real x }]

def atFields (E : ExecSpec F) (x : F) : ExecSpec Unit where
  prog _ := E.prog x
  reads := E.reads
  bti_reads := E.bti_reads
  prog_reads _ := E.prog_reads x

end IsaWitness.Std.FieldReadyBtiStep
