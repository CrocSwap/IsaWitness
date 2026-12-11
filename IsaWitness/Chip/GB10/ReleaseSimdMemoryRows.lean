/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Chip.GB10.SimdSingleOutcome
import all IsaWitness.Chip.GB10.SimdSingleOutcome
public import IsaWitness.Chip.GB10.SimdPairOutcome
import all IsaWitness.Chip.GB10.SimdPairOutcome
public import IsaWitness.Chip.GB10.SimdStructureOutcome
import all IsaWitness.Chip.GB10.SimdStructureOutcome

public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Chip

open Forms.SimdFpImmediate in
open LdrPost in
private noncomputable def ldrPostVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (SignedSimdReleaseBacking form s .postIndexed true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ldrPostVector_selected (real := real) x s ready phase latch chip backing) program


open Forms.SimdFpImmediate in
open LdrPre in
private noncomputable def ldrPreVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (SignedSimdReleaseBacking form s .preIndexed true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ldrPreVector_selected (real := real) x s ready phase latch chip backing) program


open Forms.SimdFpUnsigned in
open Ldr in
private noncomputable def ldrVectorURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      SimdReadReleaseBacking before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ldrVectorU_selected (real := real) x s ready phase latch chip backing) program


open Forms.SimdFpImmediate in
open StrPost in
private noncomputable def strPostVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (SignedSimdReleaseBacking form s .postIndexed false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_strPostVector_selected (real := real) x s ready phase latch chip backing) program


open Forms.SimdFpImmediate in
open StrPre in
private noncomputable def strPreVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (SignedSimdReleaseBacking form s .preIndexed false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_strPreVector_selected (real := real) x s ready phase latch chip backing) program


open Forms.SimdFpUnsigned in
open Str in
private noncomputable def strVectorURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      SimdStoreReleaseScope before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_strVectorU_selected (real := real) x s ready phase latch chip backing) program


open Forms.SimdFpRegister in
open Ldr in
private noncomputable def ldrRegVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (RegisterSimdReleaseBacking form s true x.rn x.rm x.optionBits x.scaleBit
      (transferSize x.high x.size)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ldrRegVector_selected (real := real) x s ready phase latch chip backing) program


open Forms.SimdFpRegister in
open Str in
private noncomputable def strRegVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (RegisterSimdReleaseBacking form s false x.rn x.rm x.optionBits x.scaleBit
      (transferSize x.high x.size)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_strRegVector_selected (real := real) x s ready phase latch chip backing) program


open Forms.SimdFpImmediate in
open Ldur in
private noncomputable def ldurVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (SignedSimdReleaseBacking form s .unscaled true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ldurVector_selected (real := real) x s ready phase latch chip backing) program


open Forms.SimdFpImmediate in
open Stur in
private noncomputable def sturVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (SignedSimdReleaseBacking form s .unscaled false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_sturVector_selected (real := real) x s ready phase latch chip backing) program

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Chip
open Forms.SimdFpPair Regime Exception IsaWitness.Std.Mem.Store

open LdpPost in
private noncomputable def ldpPostVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (PairVectorLoadRelease form s .postIndexed x.rn x.rt x.rt2 x.imm x.opc) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ldpPostVector_selected (real := real) x s ready phase latch chip backing) program


open LdpOffset in
private noncomputable def ldpOffsetVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (PairVectorLoadRelease form s .offset x.rn x.rt x.rt2 x.imm x.opc) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ldpOffsetVector_selected (real := real) x s ready phase latch chip backing) program


open StpPost in
private noncomputable def stpPostVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (PairVectorStoreRelease form s .postIndexed x.rn x.rt x.imm x.opc) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_stpPostVector_selected (real := real) x s ready phase latch chip backing) program


open StpPre in
private noncomputable def stpPreVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (PairVectorStoreRelease form s .preIndexed x.rn x.rt x.imm x.opc) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_stpPreVector_selected (real := real) x s ready phase latch chip backing) program


open StpOffset in
private noncomputable def stpOffsetVectorRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (PairVectorStoreRelease form s .offset x.rn x.rt x.imm x.opc) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_stpOffsetVector_selected (real := real) x s ready phase latch chip backing) program

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Chip
open Forms.SimdStructure Regime IsaWitness.Std.Mem.Store Exception
open IsaWitness.Std.Forms.SimdStructure

open Ld1Lane in
private noncomputable def ld1LaneRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (SingleStructureRelease form [7, 4338] s true x.rn none (operands x)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ld1Lane_selected (real := real) x s ready phase latch chip backing) program


open St1LanePost in
private noncomputable def st1LanePostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (SingleStructureRelease form [4355] s false x.rn (some x.rm) (operands x)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_st1LanePost_selected (real := real) x s ready phase latch chip backing) program


open Ld1 in
private noncomputable def ld1StructureRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (MultipleStructureRelease form [7] s true x.rn none (memorySize x.q x.size) (operands x)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ld1Structure_selected (real := real) x s ready phase latch chip backing) program


open Ld1MultiplePost in
private noncomputable def ld1StructurePostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (MultipleStructureRelease form [] s true x.rn (some x.rm) (memorySize x.q x.size) (operands x)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ld1StructurePost_selected (real := real) x s ready phase latch chip backing) program


open Ld2 in
private noncomputable def ld2StructureRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (MultipleStructureRelease form [7] s true x.rn none (memorySize x.q x.size) (operands x)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_ld2Structure_selected (real := real) x s ready phase latch chip backing) program


open St1 in
private noncomputable def st1StructureRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (MultipleStructureRelease form [7] s false x.rn none (memorySize x.q x.size) (operands x)) ∧
      (SelectedExtraAt (real := real) Extra (encode x) s)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, program⟩ := side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_st1Structure_selected (real := real) x s ready phase latch chip backing) program

end

noncomputable def releaseSimdMemoryRows : List ReleaseOutcomeForm := [
  ldrPostVectorRow, ldrPreVectorRow, ldrVectorURow, strPostVectorRow, strPreVectorRow, strVectorURow, ldrRegVectorRow, strRegVectorRow, ldurVectorRow, sturVectorRow, ldpPostVectorRow, ldpOffsetVectorRow, stpPostVectorRow, stpPreVectorRow, stpOffsetVectorRow, ld1LaneRow, st1LanePostRow, ld1StructureRow, ld1StructurePostRow, ld2StructureRow, st1StructureRow
]

end IsaWitness.Chip.GB10
end
