/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Reads.Defs
import all IsaWitness.Std.Forms.ScalarFP.Reads.Defs
public import IsaWitness.Std.Forms.ScalarFP.Execution
public import IsaWitness.Std.Kit.VectorResult

public section

/-! Register dependencies shared by the scalar FP instruction forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

theorem reads_bti : ∀ l ∈ BtiStep.btiReads, l ∈ reads := by
  intro l h
  simp [reads, VectorResult.reads, h]

theorem reads_access : ∀ l ∈ accessReads, l ∈ reads := by
  intro l h
  simp [reads, VectorResult.reads, h]

theorem reads_vector (i : Fin 32) : Loc.z i ∈ reads := by
  simp [reads, VectorResult.reads_z]

theorem readV_agree (i : Fin 32) (n : Nat) : ReadsRegs reads (SimdReg.readV i n) := by
  intro r r' same
  simp only [SimdReg.readV, SimdReg.agree_Z same i (reads_vector i)]

theorem fpcr_agree : ReadsRegs reads fpcrAt := by
  intro r r' same
  have h : Loc.field .FPCR ∈ reads := by simp [reads]
  have output := congrArg (fun regs : Regs => regs.FPCR) (same _ h)
  change r.FPCR = r'.FPCR at output
  simp only [fpcrAt, output]

theorem merging_reads (fpcr : Regs → BitVec 64) (hfp : ReadsRegs reads fpcr)
    (k : Bool → Prog) (after : ∀ merge, (k merge).Reads reads) : (askMerging fpcr k).Reads reads := by
  have select (full : Bool) : (testRegs (fun r => mergeIfFull (fpcr r) full r) (k true) (k false)).Reads reads := by
    apply testRegs_reads _ (after true) (after false)
    intro r r' same
    have ha : Loc.field .FeatureImpl ∈ reads := reads_access _
      (by decide : Loc.field .FeatureImpl ∈ accessReads)
    simp only [mergeIfFull, hfp r r' same, FeatureGate.feature_agree .FEAT_AFP same ha]
  unfold askMerging
  exact testRegs_reads (by simd_reads reads_access) (askFullA64_reads reads_access select) (select true)

theorem calculation_reads {α : Type} (fmt : Format) (dst mergeSource : Fin 32) (operands : Regs → α)
    (operandsAgree : ReadsRegs reads operands) (arithmetic : α → BitVec 64 → Effects (BitVec fmt.bits)) :
    (calculation fmt dst mergeSource operands arithmetic).Reads reads := by
  have finishReads (seed : BitVec 128) (value : BitVec fmt.bits) : (finish fmt dst seed value).Reads reads := by
    apply SimdReg.writeV_reads _ _ reads_access
    · intro l h
      simp [reads, VectorResult.reads, h]
    · intro l h
      simp [reads, VectorResult.reads, h]
    · exact reads_vector dst
    · exact fun _ _ _ => rfl
  have fpReads (args : α) (seed : BitVec 128) :
      (Prog.peek fpcrAt (fun current => (arithmetic args current).lower (finish fmt dst seed))).Reads reads :=
    .peek fpcr_agree (fun current =>
      (arithmetic args current).lower_reads _ reads_access (by simp [reads]) (finishReads seed))
  have branches (args : α) (fpcr : BitVec 64) : (accumulate fmt dst fpcr mergeSource (arithmetic args)).Reads reads := by
    unfold accumulate
    apply merging_reads _ (fun _ _ _ => rfl)
    intro merge
    cases merge
    · exact fpReads args _
    · exact .peek (readV_agree mergeSource 128) (fpReads args)
  unfold calculation
  exact checkFpen_reads reads_access (.peek operandsAgree (fun args => .peek fpcr_agree (branches args)))

theorem binaryOperands_agree (fmt : Format) (n m : Fin 32) : ReadsRegs reads (binaryOperands fmt n m) := by
  intro r r' same
  simp only [binaryOperands, readV_agree n fmt.bits r r' same, readV_agree m fmt.bits r r' same]

theorem fusedOperands_agree (fmt : Format) (a n m : Fin 32) : ReadsRegs reads (fusedOperands fmt a n m) := by
  intro r r' same
  simp only [fusedOperands, readV_agree a fmt.bits r r' same,
    readV_agree n fmt.bits r r' same, readV_agree m fmt.bits r r' same]

theorem format_program_reads (ftype : BitVec 2) (program : Format → Prog)
    (each : ∀ fmt, (program fmt).Reads reads) : (formatProgram ftype program).Reads reads :=
  format_reads ftype program (reads_access _ (by decide : Loc.field .FeatureImpl ∈ accessReads)) each


end IsaWitness.Std.Forms.ScalarFP
