/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.AccDescEL0` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- The drawn descriptor at site 769 from state `s`. -/
def adDraw (s : State) : AccessDescriptor :=
  match undefined_AccessDescriptor (nextLabel 769 s) () (bumpState 769 s) with
  | .ok v _ => v
  | .error _ _ => default

/-- The TME transactional flag. -/
def tmeFlag (r : Regs) : Bool := featureAt r .FEAT_TME && ((Register.TSTATE.get r).depth >b 0)

/-- The descriptor's access level. -/
def accEL (privileged : Bool) (r : Regs) : BitVec 2 := if (!privileged) = true then EL0 else
    r.PSTATE.EL

/-- The descriptor of an EL0 general-purpose access, from the draw `D`. -/
def accGPR0 (memop : MemOp) (nontemporal privileged tagchecked : Bool) (D : AccessDescriptor) (r :
    Regs) :
    AccessDescriptor :=
  accGPR memop nontemporal tagchecked D (accEL privileged r) (security0 r) (mpamGPR0 r) (tmeFlag r)

/-- The value-unused draws after the descriptor draw. -/
def accSites (r : Regs) : List Nat := security0Sites r ++ mpamGPR0Sites r

/-- `CreateAccDescGPR` at EL0 as a program: the draw, the value-unused draws, then the descriptor.
  -/
def accGPRProg (memop : MemOp) (nontemporal privileged tagchecked : Bool) (k : AccessDescriptor →
    Prog) : Prog :=
  .choose 769 (.model .AccessDescriptor) fun D =>
    .skip accSites (.peek (accGPR0 memop nontemporal privileged tagchecked D) k)

end IsaWitness.Std.Mem
