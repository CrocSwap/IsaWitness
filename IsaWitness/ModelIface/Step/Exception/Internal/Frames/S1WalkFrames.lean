/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.StageOA
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_S1EPD
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_TTEntryAddress
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_OAOutOfRange
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_S1NextWalkStateLeaf
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_S1InitialTTWState
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_ContiguousBitFaults
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_TTWalkMECID
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_S1SLTTEntryAddress
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_BlocknTFaults
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_DecodeDescriptorType
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_S1DCacheEnabled
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.ContiguousSize
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_S1NextWalkStateTable
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.CreateAccDescS1TTW
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.NormalNCMemAttr
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.AArch64_S1AMECFault
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.IMPDEF_boolean
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.undefined_PhysMemRetStatus
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.EL2Enabled
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.undefined_TLBContext
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.undefined_TLBRecord
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.undefined_FaultRecord
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.undefined_DescriptorType
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.undefined_AddressDescriptor
public import
    IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.UNKNOWN_AddressDescriptor
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.UNKNOWN_TTWState
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.S1WalkFrames.UNKNOWN_bits
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultRead
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultWrite
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultTTE
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk-snapshot frames for every live leaf of the EL20 stage-1 walk

Names follow `S1WF.<model name>` so the walk proofs can find a leaf's frame by the leaf's own name
(`ev_known S1WF`). Generated leaves live in `S1WalkFrames/`, one frame per file; the rest are below.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Translate.Proof IsaWitness.Std.Kit.Core.ObservationFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false

/-- `PhysMemRead` under the walk-snapshot name scheme (reuses the cache fault frame on main). -/
theorem S1WF.ArmFull.Functions.PhysMemRead (a0 : AddressDescriptor) (a1 : Nat)
    (a2 : AccessDescriptor) (a3 : Option TranslationInfo) :
    Preserves walkSnapshot (PhysMemRead a0 a1 a2 a3) :=
  cacheRead_snapshot a0 a1 a2 a3

/-- `PhysMemWrite` under the walk-snapshot name scheme (reuses the cache fault frame on main). -/
theorem S1WF.ArmFull.Functions.PhysMemWrite (a0 : AddressDescriptor) (a1 : Nat)
    (a2 : AccessDescriptor) (a3 : Option TranslationInfo)
    (a4 : BitVec (8 * a1)) :
    Preserves walkSnapshot (PhysMemWrite a0 a1 a2 a3 a4) :=
  cacheWrite_snapshot a0 a1 a2 a3 a4

/-- `CreateAccDescTTEUpdate` under the walk-snapshot name scheme (reuses the cache fault frame on
    main). -/
theorem S1WF.ArmFull.Functions.CreateAccDescTTEUpdate (a0 : AccessDescriptor) :
    Preserves walkSnapshot (CreateAccDescTTEUpdate a0) :=
  cacheTTE_snapshot a0

theorem preserves_of_frameOk {α : Type} {m : SailM α}
    (h : FrameOk m) : Preserves walkSnapshot m := by
  intro s
  obtain ⟨v, t, hr, fr⟩ := h s
  rw [hr]
  exact congrArg (Footprint.restore walkWrites default) fr.1

theorem S1WF.ArmFull.occLabel (a0 : Nat) : Preserves walkSnapshot (ArmFull.occLabel a0) :=
  preserves_of_frameOk (FrameOk.occ a0)
theorem S1WF.ArmFull.undefined_bool_at (a0 : ChoiceLabel) (a1 : Unit) :
    Preserves walkSnapshot (ArmFull.undefined_bool_at a0 a1) :=
      preserves_of_frameOk (FrameOk.undefBool a0)
theorem S1WF.ArmFull.undefined_bitvector_at (a0 : ChoiceLabel) (a1 : Nat) :
    Preserves walkSnapshot (ArmFull.undefined_bitvector_at a0 a1) :=
      preserves_of_frameOk (FrameOk.undefBvAt a0 a1)
theorem S1WF.ArmFull.assert (a0 : Bool) (a1 : String) : Preserves walkSnapshot
    (ArmFull.assert a0 a1) :=
  by
  intro s
  cases a0 <;> rfl

end
