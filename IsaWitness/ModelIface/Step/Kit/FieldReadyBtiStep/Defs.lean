/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.RangedBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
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

@[expose]
def DecodeEq (enc : F → BitVec 32) (body : F → SailM Unit) (f : Form) (sites : F → List Nat) : Prop
    :=
  ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
    UserReady f s → __DecodeA64 (real := real) pc (enc x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (bumpsState (sites x) { s with regs := Register.SEE.set f.seeIndex s.regs })

def atFields (E : ExecSpec F) (x : F) : ExecSpec Unit where
  prog _ := E.prog x
  reads := E.reads
  bti_reads := E.bti_reads
  prog_reads _ := E.prog_reads x

end IsaWitness.Std.FieldReadyBtiStep
