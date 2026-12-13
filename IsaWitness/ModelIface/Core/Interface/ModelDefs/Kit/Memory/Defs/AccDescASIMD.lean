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
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false
def accASIMD (memop : MemOp) (nontemporal tagchecked : Bool) (seed : AccessDescriptor)
    (el : BitVec 2) (security : SecurityState) (mpam : MPAMinfo) (streaming transactional : Bool) :
    AccessDescriptor :=
  { accGPR memop nontemporal tagchecked seed el security mpam transactional with
    acctype := .AccessType_ASIMD
    streamingsve := streaming }

def accASIMD0 (memop : MemOp) (nontemporal tagchecked : Bool)
    (seed : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  accASIMD memop nontemporal tagchecked seed r.PSTATE.EL (security0 r)
    (mpamASIMD0 r) (streaming r) (tmeFlag r)

def accVectorSites (r : Regs) : List Nat := security0Sites r ++ mpamASIMD0Sites r

def accASIMDProg (memop : MemOp) (nontemporal tagchecked : Bool) (k : AccessDescriptor → Prog) :
    Prog :=
  .choose 769 (.model .AccessDescriptor) fun seed =>
    .skip accVectorSites (.peek (accASIMD0 memop nontemporal tagchecked seed) k)

end IsaWitness.Std.Mem
