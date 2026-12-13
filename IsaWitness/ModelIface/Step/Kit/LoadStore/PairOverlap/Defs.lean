/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The C47 selection for a load pair naming the same destination twice, before end of decode. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

inductive PairAction where
  | transfer (unknown : Bool)
  | undefined
  | stop

def pairAction (rank : Int) : PairAction :=
  if Sail.Int.toNatChecked rank == 0 then .stop
  else if Sail.Int.toNatChecked rank == 1 then .undefined
  else .transfer true

def pairOverlap (overlap : Bool) (k : PairAction → Prog) : Prog :=
  if overlap then .choose 1197 (.range 0 2) (fun rank => k (pairAction rank))
  else k (.transfer false)

noncomputable def pairOverlapModel (overlap : Bool) (m : PairAction → SailM Unit) : SailM Unit := do
  if overlap then
    let rank ← undefined_range_at (← occLabel 1197) 0 2
    m (pairAction rank)
  else m (.transfer false)

end IsaWitness.Std.LdstKit
