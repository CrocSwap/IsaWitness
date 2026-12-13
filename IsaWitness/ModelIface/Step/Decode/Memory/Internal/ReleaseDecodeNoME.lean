/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ArithmeticDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ControlDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.FpDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.GprPairDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.IndexedMemoryDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedExclusiveDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarMemoryDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdPairDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdSingleMemoryDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdStructureDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemAliasDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemExceptionDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemRegisterDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ReleaseBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.SimdFpPair IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Forms.System

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

structure ReleaseDecoderNoMEScope (context authConfiguration registerReady : State → Prop)
    (systemReady : Sys.Fields → State → Prop)
    (exclusiveLoadBacking : BitVec 5 → Nat → Bool → State → Prop)
    (exclusiveStoreBacking : BitVec 5 → Nat → Bool → Bool → State → Prop) : Prop where
  cntd : ∀ (real : Type) [SailReal real] (x : Forms.Sve.Cntd.Fields) (s : State),
    UserReady Forms.Sve.Cntd.form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    NoME (__DecodeExecute (real := real) .__A64 (Forms.Sve.Cntd.encode x)) s
  exclusive : ExclusiveMemoryNoMEScope context exclusiveLoadBacking exclusiveStoreBacking
  systemException : SystemExceptionNoMEScope context
  systemAlias : SystemAliasNoMEScope context authConfiguration
  systemRegister : SystemRegisterNoMEScope context registerReady systemReady

variable {context registerReady : State → Prop}
    {systemReady : Sys.Fields → State → Prop}
    {fpControl : Regs → Prop}
    {authConfiguration : State → Prop}
    {scalarReadBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {scalarWriteBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {atomicBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {exclusiveLoadBacking : BitVec 5 → Nat → Bool → State → Prop}
    {exclusiveStoreBacking : BitVec 5 → Nat → Bool → Bool → State → Prop}
    {gprPairReadBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {gprPairWriteBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {gprSignedPairBacking : BitVec 64 → AccessDescriptor → State → Prop}
    {simdPairLoadBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 5 →
      BitVec 7 → BitVec 2 → Prop}
    {simdPairStoreBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 7 →
      BitVec 2 → Prop}
    {simdSignedBacking : Form → State → VectorImmediateMode → Bool → BitVec 5 → BitVec 64 →
      Option VectorTransferSize → Prop}
    {simdRegisterBacking : Form → State → Bool → BitVec 5 → BitVec 5 → BitVec 3 → BitVec 1 →
      Option VectorTransferSize → Prop}
    {simdReadBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {simdStoreBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {simdMultipleStructureBacking : Form → List Nat → State → Bool → BitVec 5 → Option (BitVec 5) →
      StructureSize → Option StructureShape → Prop}
    {simdSingleStructureBacking : Form → List Nat → State → (load : Bool) → BitVec 5 →
      Option (BitVec 5) → Option (SingleStructureFormat load) → Prop}
    {simdStructureReachable : Bool → StructureSize → BitVec 64 → Nat → AccessDescriptor →
      State → State → Prop}

/-- The release decoder catalogue with the selected system-operation backing attached. -/
@[expose] def releaseNoMEBranchForms (scope : ReleaseBranchScope context
      fpControl authConfiguration scalarReadBacking scalarWriteBacking atomicBacking
      exclusiveLoadBacking exclusiveStoreBacking gprPairReadBacking gprPairWriteBacking
          gprSignedPairBacking
      simdPairLoadBacking simdPairStoreBacking simdSignedBacking simdRegisterBacking simdReadBacking
          simdStoreBacking
      simdMultipleStructureBacking simdSingleStructureBacking simdStructureReachable)
    (registerReady : State → Prop) (systemReady : Sys.Fields → State → Prop) :
    List (BranchDecodeForm context) :=
  systemRegisterNoMEBranchForms scope.bti scope.systemRegister registerReady systemReady ++
  indexedPairBranchForms scope.gprPair ++
  fpConversionBranchForms scope.bti scope.fpAccess scope.fpExceptions scope.fpExceptionScope ++
  atomicMemoryBranchForms scope.atomicMemory ++
  exclusiveMemoryBranchForms scope.exclusiveMemory ++
  simdStructureBranchForms scope.simdStructure ++
  simdPairBranchForms scope.simdPair ++
  simdSingleMemoryBranchForms scope.simdSingleMemory ++
  orderedMemoryBranchForms scope.orderedMemory ++
  offsetPairBranchForms scope.gprPair ++
  exceptionBranchForms scope.systemException ++
  indexedMemoryBranchForms scope.indexedMemory ++
  branchInstructionForms scope.bti scope.gcsDisabled ++
  systemAliasNoMEBranchForms scope.systemAlias ++
  scalarMemoryBranchForms scope.scalarMemory ++
  fpArithmeticBranchForms scope.bti scope.fpAccess scope.fpExceptions scope.fpExceptionScope ++
  arithmeticBranchForms scope.bti scope.simdAccess ++ cntdBranchForms scope.cntd

theorem releaseNoMEBranchForms_forms (scope : ReleaseBranchScope context
      fpControl authConfiguration scalarReadBacking scalarWriteBacking atomicBacking
      exclusiveLoadBacking exclusiveStoreBacking gprPairReadBacking gprPairWriteBacking
          gprSignedPairBacking
      simdPairLoadBacking simdPairStoreBacking simdSignedBacking simdRegisterBacking simdReadBacking
          simdStoreBacking
      simdMultipleStructureBacking simdSingleStructureBacking simdStructureReachable) :
    (releaseNoMEBranchForms scope registerReady systemReady).map (·.form) =
      (releaseBranchForms scope).map (·.form) := by
  have registers :
      (systemRegisterNoMEBranchForms scope.bti scope.systemRegister registerReady systemReady).map
          (·.form) =
        (systemRegisterBranchForms scope.bti scope.systemRegister).map (·.form) := rfl
  have aliases : (systemAliasNoMEBranchForms scope.systemAlias).map (·.form) =
      (aliasBranchForms scope.systemAlias).map (·.form) := rfl
  simp only [releaseNoMEBranchForms, releaseBranchForms, List.map_append, registers, aliases]

private theorem decodeRows_noME_append {left right : List (BranchDecodeForm context)}
    (leftChecked : ∀ row ∈ left, row.NoModelError) (rightChecked : ∀ row ∈ right, row.NoModelError)
        :
    ∀ row ∈ left ++ right, row.NoModelError := by
  intro row present
  rcases List.mem_append.mp present with inLeft | inRight
  · exact leftChecked row inLeft
  · exact rightChecked row inRight

theorem releaseNoMEBranchForms_checked (scope : ReleaseBranchScope context
      fpControl authConfiguration scalarReadBacking scalarWriteBacking atomicBacking
      exclusiveLoadBacking exclusiveStoreBacking gprPairReadBacking gprPairWriteBacking
          gprSignedPairBacking
      simdPairLoadBacking simdPairStoreBacking simdSignedBacking simdRegisterBacking simdReadBacking
          simdStoreBacking
      simdMultipleStructureBacking simdSingleStructureBacking simdStructureReachable)
    (clean : ReleaseDecoderNoMEScope context authConfiguration registerReady systemReady
      exclusiveLoadBacking exclusiveStoreBacking) :
    ∀ row ∈ releaseNoMEBranchForms scope registerReady systemReady, row.NoModelError := by
  unfold releaseNoMEBranchForms
  repeat' apply decodeRows_noME_append
  · exact systemRegisterNoMEForms_noModelError scope.bti scope.systemRegister clean.systemRegister
  · exact indexedPairForms_noModelError scope.gprPair
  · exact fpConversionForms_noModelError scope.bti scope.fpAccess scope.fpExceptions
      scope.fpExceptionScope
  · exact atomicMemoryForms_noModelError scope.atomicMemory
  · exact exclusiveMemoryForms_noModelError scope.exclusiveMemory clean.exclusive
  · exact simdStructureForms_noModelError scope.simdStructure
  · exact simdPairForms_noModelError scope.simdPair
  · exact simdSingleMemoryForms_noModelError scope.simdSingleMemory
  · exact orderedMemoryForms_noModelError scope.orderedMemory
  · exact offsetPairForms_noModelError scope.gprPair
  · exact exceptionForms_noModelError scope.systemException clean.systemException
  · exact indexedMemoryForms_noModelError scope.indexedMemory
  · exact branchInstructionForms_noModelError scope.bti scope.gcsDisabled
  · exact systemAliasNoMEForms_noModelError scope.systemAlias clean.systemAlias
  · exact scalarMemoryForms_noModelError scope.scalarMemory
  · exact fpArithmeticForms_noModelError scope.bti scope.fpAccess scope.fpExceptions
      scope.fpExceptionScope
  · exact arithmeticForms_noModelError scope.bti scope.simdAccess
  · intro row present
    obtain rfl := List.mem_singleton.mp present
    unfold BranchDecodeForm.NoModelError
    intro real _ _ x s ready off encoding matched _
    exact clean.cntd real x s ready off encoding matched

/-- All A/B/C decoder forms exclude model errors at their architectural selection. -/
theorem releaseDecodeNoMEEvidence (scope : ReleaseBranchScope context
      fpControl authConfiguration scalarReadBacking scalarWriteBacking atomicBacking
      exclusiveLoadBacking exclusiveStoreBacking gprPairReadBacking gprPairWriteBacking
          gprSignedPairBacking
      simdPairLoadBacking simdPairStoreBacking simdSignedBacking simdRegisterBacking simdReadBacking
          simdStoreBacking
      simdMultipleStructureBacking simdSingleStructureBacking simdStructureReachable)
    (clean : ReleaseDecoderNoMEScope context authConfiguration registerReady systemReady
      exclusiveLoadBacking exclusiveStoreBacking) :
    (releaseNoMEBranchForms scope registerReady systemReady).length = 236 ∧
    ∀ (real : Type) [SailReal real] [SailReal.Laws real] (s : State), Debug.Off s →
      ThisInstrA64 s.regs → branchDecodeSelected
          (releaseNoMEBranchForms scope registerReady systemReady) s →
      NoME (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)) s := by
  refine ⟨?_, fun real _ _ s off latch selected =>
    selectedDecodeNoModelError (releaseNoMEBranchForms_checked scope clean) s off latch selected⟩
  have same := congrArg List.length (releaseNoMEBranchForms_forms (registerReady := registerReady)
    (systemReady := systemReady) scope)
  simpa only [List.length_map, releaseBranchForms_length scope] using same

end IsaWitness.Std.UserView.Decode
end
