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
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.AccDesc` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
/-- The access descriptor `CreateAccDescGPR` builds, from the draw `D`, the access level `el`, the
security state `ss`,
the MPAM information `mp` and the transactional flag `tr`. -/
def accGPR (memop : MemOp) (nontemporal tagchecked : Bool) (D : AccessDescriptor) (el : BitVec 2)
    (ss : SecurityState) (mp : MPAMinfo) (tr : Bool) : AccessDescriptor :=
  { acctype := AccessType.AccessType_GPR, el := el, ss := ss, acqsc := false, acqpc := false, relsc
      := false,
    limitedordered := false, exclusive := false, atomicop := false, modop := D.modop, nontemporal :=
        nontemporal,
    read := memop == MemOp.MemOp_LOAD, write := memop == MemOp.MemOp_STORE, cacheop := D.cacheop,
    opscope := D.opscope, cachetype := D.cachetype, pan := true, transactional := tr, nonfault :=
        false,
    firstfault := false, first := false, contiguous := false, streamingsve := false, ls64 := false,
        mops := false,
    rcw := false, rcws := false, toplevel := D.toplevel, varange := D.varange, a32lsmd := false,
    tagchecked := tagchecked, tagaccess := false, mpam := mp, noret := false }

end IsaWitness.Std.Mem
