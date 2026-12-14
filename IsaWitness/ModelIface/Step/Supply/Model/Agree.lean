/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Model.Agree
theorem agree_SP_EL0 {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.field .SP_EL0 ∈ ls) :
    r.SP_EL0 = r'.SP_EL0 := by
  have := congrArg (fun q : Regs => q.SP_EL0) (h _ hm); simpa [Loc.copy] using this

theorem agree_BTC {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.field .BTypeCompatible ∈ ls) :
    r.BTypeCompatible = r'.BTypeCompatible := by
  have := congrArg (fun q : Regs => q.BTypeCompatible) (h _ hm); simpa [Loc.copy] using this

theorem agree_BTYPE {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.pstate .BTYPE ∈ ls) :
    r.PSTATE.BTYPE = r'.PSTATE.BTYPE := by
  have := congrArg (fun q : Regs => q.PSTATE.BTYPE) (h _ hm); simpa
      [Loc.copy, PField.set, PField.get] using this

end IsaWitness.ModelIface.Step.Supply.Model.Agree

namespace IsaWitness.Std
export IsaWitness.ModelIface.Step.Supply.Model.Agree (agree_SP_EL0 agree_BTC agree_BTYPE)
end IsaWitness.Std
