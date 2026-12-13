/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Fetch.FetchStmt` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false
/-- An aligned, legal EL0 A64 fetch in the scope of the translation equivalence.
The software-step control is the SS field used by `Debug.Off.mdscr`. -/
structure FetchScope (s : State) : Prop where
  ready : FetchReady s
  softwareStepOff : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1
  scope : ∃ (acc : AccessDescriptor) (c : Cfg),
    ifetchAcc s = some acc ∧ InScope s s.regs._PC acc c

end IsaWitness.Std.UserView
