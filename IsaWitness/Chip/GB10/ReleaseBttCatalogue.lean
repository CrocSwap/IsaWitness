/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveCntdRelease
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ReleaseBttCatalogue
public import IsaWitness.Chip.GB10.SystemRegisterWriteSelectedBtt
import IsaWitness.Chip.GB10.MsrRegisterDecode
public import IsaWitness.Chip.GB10.SystemRegisterReadSelectedBtt
public import IsaWitness.Chip.GB10.SystemSelectedBtt
public import IsaWitness.Chip.GB10.IndexedPairMemoryBtt
public import IsaWitness.Chip.GB10.SignedPairMemoryBtt
public import IsaWitness.Chip.GB10.ScalarFpRemainingBtt
public import IsaWitness.Std.UserView.Frame.Internal.LatchedCycleBtt
public import IsaWitness.Chip.GB10.ScalarImmediateMemoryBtt
public import IsaWitness.Chip.GB10.ScalarUnscaledMemoryBtt
public import IsaWitness.Chip.GB10.ScalarRegisterOffsetBtt
public import IsaWitness.Chip.GB10.SystemAliasBtt
public import IsaWitness.Chip.GB10.SystemExceptionBtt
public import IsaWitness.Chip.GB10.OrderedMemoryBtt
public import IsaWitness.Chip.GB10.AtomicMemoryBtt
import IsaWitness.Chip.GB10.AtomicMemoryBranchScope
public import IsaWitness.Chip.GB10.ExclusiveMemoryBtt
public import IsaWitness.Chip.GB10.SimdMultipleStructureBtt
import IsaWitness.Chip.GB10.SimdStructureBranchScope
public import IsaWitness.Chip.GB10.SimdSingleStructureBtt
public import IsaWitness.Chip.GB10.SimdSignedMemoryBtt
public import IsaWitness.Chip.GB10.SimdPairMemoryBtt
public import IsaWitness.Chip.GB10.SimdRegisterMemoryBtt
public import IsaWitness.Chip.GB10.SimdUnsignedMemoryBtt
import IsaWitness.Chip.GB10.SimdSingleMemoryBranchScope
public import IsaWitness.Chip.GB10.ScalarPairMemoryBtt
public import IsaWitness.Chip.GB10.ScalarIndexedMemoryBtt
public import IsaWitness.Chip.GB10.ReleaseBranchBtt
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarBtt
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpBtt
import all IsaWitness.Chip.GB10.ScalarFpEffectDecodeLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorBtt
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftDecodeBtt
public import IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.Model.BtiStep

public section

/-! GB10 release decoder selection at the actual instruction latch. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.VectorArithmetic IsaWitness.Std.Forms.VectorLogical
open IsaWitness.Std.Forms.VectorPermute IsaWitness.Std.Forms.VectorTransfer IsaWitness.Std.Forms.ScalarFP
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.System IsaWitness.Std.Forms.Branch

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxHeartbeats 3000000

private abbrev BranchForm := BranchDecodeForm (fun s => MatchesChipFull gb10 s.regs)

private theorem gb10BranchBtiScope : BranchBtiScope (fun s => MatchesChipFull gb10 s.regs) :=
  fun sites s ready off latch matched => gb10_takenBtiEdge_of_matches sites s ready off latch matched

private theorem gb10BranchFpAccessScope : BranchFpAccessScope (fun s => MatchesChipFull gb10 s.regs) :=
  fun sites s ready off latch matched => gb10_fpAccessEdge_atPrefix sites s ready off latch matched

private theorem gb10BranchSystemAccessScope :
    BranchSystemAccessScope (fun s => MatchesChipFull gb10 s.regs) where
  mrs x s matched := gb10_mrs_access_run x {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs} matched
  msr x s matched := gb10_msr_access_run x {s with regs := Register.SEE.set Msr.form.seeIndex s.regs} matched
  sys x s matched := gb10_sys_access_run x {s with regs := Register.SEE.set Sys.form.seeIndex s.regs} matched

private theorem gb10ReleaseBranchScope :
    ReleaseBranchScope (fun s => MatchesChipFull gb10 s.regs)
      FpControlScope (fun s =>
    VheWitnessShape s ∧ vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs) ∧ NonSecureCycle s.regs) GprReadReleaseBacking GprStoreReleaseScope AtomicReleaseBacking
      ExclusiveLoadRelease ExclusiveStoreRelease GprPairReadReleaseBacking GprPairStoreReleaseScope SignedPairReleaseBacking
      PairVectorLoadRelease PairVectorStoreRelease SignedSimdReleaseBacking RegisterSimdReleaseBacking SimdReadReleaseBacking SimdStoreReleaseScope
      MultipleStructureRelease SingleStructureRelease StructureAccessReachable where
  cntd := @gb10_cntd_btt
  bti := gb10BranchBtiScope
  simdAccess := fun sites s ready off latch matched => gb10_advSimdAccessEdge_atPrefix sites s ready off latch matched
  fpAccess := gb10BranchFpAccessScope
  fpExceptions := gb10_fpExceptionEdges
  fpExceptionScope := fpScope_atPrefix
  gcsDisabled := fun _ matched => gb10_no_gcs matched
  systemRegister := gb10BranchSystemAccessScope
  systemException := gb10SystemExceptionBranchScope
  systemAlias := gb10SystemAliasBranchScope
  scalarMemory := gb10ScalarMemoryBranchScope
  indexedMemory := gb10IndexedMemoryBranchScope
  orderedMemory := gb10OrderedMemoryBranchScope
  atomicMemory := gb10AtomicMemoryBranchScope
  exclusiveMemory := gb10ExclusiveMemoryBranchScope
  gprPair := gb10GprPairBranchScope
  simdPair := gb10SimdPairBranchScope
  simdSingleMemory := gb10SimdSingleMemoryBranchScope
  simdStructure := gb10SimdStructureBranchScope

private def branchForms : List BranchForm := releaseBranchForms gb10ReleaseBranchScope

def gb10BranchDecodeForms : List Form := branchForms.map (·.form)

theorem gb10BranchDecodeForms_length : gb10BranchDecodeForms.length = 236 := by
  simpa only [gb10BranchDecodeForms, branchForms, List.length_map] using
    releaseBranchForms_length gb10ReleaseBranchScope

/-- A selected GB10 release instruction carries the decoded operands and the
form's source prerequisites at the actual latched state. -/
def gb10BranchDecodeSelected (s : State) : Prop := branchDecodeSelected branchForms s

theorem gb10_selectedDecodeKeepsBtt {real : Type} [SailReal real] [SailReal.Laws real]
    (s : State) (step : StepReady s) (encoding : ThisInstrA64 s.regs) (selected : gb10BranchDecodeSelected s) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)) s :=
  Decode.selectedDecodeKeepsBtt s step encoding selected

theorem gb10_selectedCycleKeepsBtt {real : Type} [SailReal real] [SailReal.Laws real]
    {P I E : State → Prop} (inv : LatchedCycleInv P I E gb10BranchDecodeSelected) (s : State) (live : P s) :
    BttNotReset (Kit.Core.ObservationFrame.stateOf ((__TopLevel (real := real) () : SailM Unit) s)).regs :=
  Decode.selectedCycleKeepsBtt inv s live


end IsaWitness.Chip.GB10
end
