/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk

@[expose] public noncomputable section

/-! Vector load, its exact V_set writeback, and the post-write statistical profile sample. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

@[expose]
def loadVectorThen (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (k : Prog) : Prog :=
  .call (fun _ => .mem (.read address size.bytes acc)) fun v =>
    (SimdReg.writeV rt (fun _ => v)).thenProg k

@[expose]
def loadVector (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) : Prog :=
  loadVectorThen size rt address acc speSIMDFPTail

@[expose]
noncomputable def loadVectorModel (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) : SailM Unit := do
  let value ← Mem_read address size.bytes acc
  V_set rt.val size.bits value
  let active ← readReg Register.SPESampleInFlight
  if active then SPESampleSIMDFPLoadStore () else pure ()

@[expose]
def ldrVectorUProg (size : VectorTransferSize) (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) :
    Prog :=
  vectorUnsignedPrefix .MemOp_LOAD rn (fun acc base => loadVector size rt (base + offset) acc)

end IsaWitness.Std.LdstKit
