/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.AccDescAtomicEL0`
that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- Base `NewAccDesc AccessType_GPR` value at EL0 from draw `D`.
`noret := false` is the state before an atomic instruction sets the field. -/
def newAccDescGPR0 (D : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  { D with
    acctype := .AccessType_GPR, el := r.PSTATE.EL, ss := security0 r,
    acqsc := false, acqpc := false, relsc := false, limitedordered := false,
    exclusive := false, rcw := false, rcws := false, atomicop := false,
    nontemporal := false, read := false, write := false, pan := false,
    nonfault := false, firstfault := false, first := false, contiguous := false,
    streamingsve := false, ls64 := false, mops := false, a32lsmd := false,
    tagchecked := false, tagaccess := false, transactional := false,
    mpam := mpamGPR0 r, noret := false }

/-- Generic EL0 descriptor program from a pure descriptor builder `f D r`. -/
def accDescProg (f : AccessDescriptor → Regs → AccessDescriptor) (k : AccessDescriptor → Prog) :
    Prog :=
  .choose 769 (.model .AccessDescriptor) fun D =>
    .skip accSites (.peek (f D) k)

def accAtomicOp0 (modop : MemAtomicOp) (acquire release tagchecked : Bool) (D : AccessDescriptor) (r
    : Regs) :
    AccessDescriptor :=
  { newAccDescGPR0 D r with
    acqsc := acquire, relsc := release, atomicop := true, modop := modop,
    read := true, write := true, pan := true,
    tagchecked := tagchecked, transactional := tmeFlag r }

def accAtomicOpProg (modop : MemAtomicOp) (acquire release tagchecked : Bool) (k : AccessDescriptor
    → Prog) : Prog :=
  accDescProg (accAtomicOp0 modop acquire release tagchecked) k

def accExLDST0 (memop : MemOp) (acqrel tagchecked : Bool) (D : AccessDescriptor) (r : Regs) :
    AccessDescriptor :=
  { newAccDescGPR0 D r with
    acqsc := (acqrel && (memop == .MemOp_LOAD)),
    relsc := (acqrel && (memop == .MemOp_STORE)),
    exclusive := true,
    read := (memop == .MemOp_LOAD), write := (memop == .MemOp_STORE),
    pan := true, tagchecked := tagchecked, transactional := tmeFlag r }

def accExLDSTProg (memop : MemOp) (acqrel tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  accDescProg (accExLDST0 memop acqrel tagchecked) k

end IsaWitness.Std.Mem
