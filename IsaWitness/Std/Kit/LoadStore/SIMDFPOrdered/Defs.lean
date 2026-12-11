/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDStructureEffects
public import IsaWitness.Std.Kit.Memory.Internal.AccDescASIMDAcqRel

public section

/-! SIMD/FP ordered loads and stores keep Sail's acquire-PC and release-SC descriptor flags. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

@[expose]
def orderedVectorProg (size : VectorTransferSize) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) : Prog :=
  checkAdvSimd <| vectorMemoryBaseProg 4428 4429 (structureOp load) rn (rn.toNat != 31)
    (markASIMDAcqRel (structureOp load)) fun acc base =>
      if load then loadVector size rt (base + offset) acc else storeVector size rt (base + offset) acc

noncomputable def orderedVectorModel (size : VectorTransferSize) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  vectorMemoryBaseModel size 4428 4429 (structureOp load) rn (rn.toNat != 31)
    (markASIMDAcqRel (structureOp load)) fun acc base =>
      if load then loadVectorModel size rt (base + offset) acc
      else (do
        let value ← V_read rt.val size.bits
        Mem_set (base + offset) size.bytes acc value
        let active ← readReg Register.SPESampleInFlight
        if active then SPESampleSIMDFPLoadStore () else pure ())

end IsaWitness.Std.LdstKit
