/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Draw

@[expose] public section

/-!
# The access descriptor of a general-purpose load or store

`CreateAccDescGPR` (the "kind" of every GPR memory access) is exactly: one oracle draw of a whole
`AccessDescriptor` at choice site 769, two reads of `PSTATE` (the model reads it twice), the model's own sub-computations (security state, MPAM information, the
TME flag), and a pure record builder `accGPR`. Six fields of the result are the draw's (`cacheop`, `cachetype`,
`modop`, `opscope`, `toplevel`, `varange`): the model never assigns them for a GPR access, so a step theorem names them
as the draw (`Prog.choose 769 (.model .AccessDescriptor)`), never as constants.
-/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- The access descriptor `CreateAccDescGPR` builds, from the draw `D`, the access level `el`, the security state `ss`,
the MPAM information `mp` and the transactional flag `tr`. -/
def accGPR (memop : MemOp) (nontemporal tagchecked : Bool) (D : AccessDescriptor) (el : BitVec 2)
    (ss : SecurityState) (mp : MPAMinfo) (tr : Bool) : AccessDescriptor :=
  { acctype := AccessType.AccessType_GPR, el := el, ss := ss, acqsc := false, acqpc := false, relsc := false,
    limitedordered := false, exclusive := false, atomicop := false, modop := D.modop, nontemporal := nontemporal,
    read := memop == MemOp.MemOp_LOAD, write := memop == MemOp.MemOp_STORE, cacheop := D.cacheop,
    opscope := D.opscope, cachetype := D.cachetype, pan := true, transactional := tr, nonfault := false,
    firstfault := false, first := false, contiguous := false, streamingsve := false, ls64 := false, mops := false,
    rcw := false, rcws := false, toplevel := D.toplevel, varange := D.varange, a32lsmd := false,
    tagchecked := tagchecked, tagaccess := false, mpam := mp }

end IsaWitness.Std.Mem
