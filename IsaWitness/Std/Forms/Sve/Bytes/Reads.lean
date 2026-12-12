/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Footprint
import all IsaWitness.Std.Forms.Sve.Bytes.Footprint
public import IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.LoadStore.SIMDFPReads.Defs
import IsaWitness.Std.Kit.LoadStore.SIMDFPReads
import all IsaWitness.Std.Kit.VectorResult.Defs
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Base.Schema.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open LdstKit SimdAccess SimdLength

theorem allBti : ∀ l ∈ BtiStep.btiReads, l ∈ reads :=
  fun l h => List.mem_append_left _ (vector_bti l h)

theorem allAccess : ∀ l ∈ accessReads, l ∈ reads :=
  fun l h => List.mem_append_left _ (vector_access l h)

theorem allLength : ∀ l ∈ SimdReg.lengthReads, l ∈ reads := by
  intro l h
  simp [reads, vectorMemoryReads, VectorResult.reads, h]

theorem zLoc (i : Fin 32) : Loc.z i ∈ reads := by
  simp [reads, vectorMemoryReads, VectorResult.reads_z]

theorem setup_reads {p : Prog} (h : p.Reads reads) :
    (testRegs streaming (lengthSetup true p) (lengthSetup false p)).Reads reads :=
  testRegs_reads (by simd_reads allAccess) (SimdReg.lengthSetup_reads allAccess true h)
    (SimdReg.lengthSetup_reads allAccess false h)

theorem p_reads (pg : Fin 16) (p : Nat) : ReadsRegs reads (pValue pg p) := by
  intro a b h
  have same : a._P[pg] = b._P[pg] := by
    have hp := congrArg (fun rs : Regs => rs._P[pg]) (h (.p pg) (by simp [reads]))
    simpa [Loc.copy] using hp
  simp only [pValue, same]

theorem z_reads (zt : Fin 32) (vl : Nat) : ReadsRegs reads (zValue zt vl) := by
  intro a b h
  simp only [zValue, SimdReg.agree_Z h zt (zLoc zt)]

theorem base_reads (rn : BitVec 5) : ReadsRegs reads (base rn) := by
  intro a b h
  unfold base
  by_cases hn : rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ite_true]
    exact agree_SP_EL0 h (by simp [reads, vectorMemoryReads])
  · have lt : rn.toNat < 31 := by have := rn.isLt; omega
    have same := agree_gpr h ⟨rn.toNat,lt⟩ (by simp [reads, vectorMemoryReads, AddSubShift.readsList])
    simp only [show (rn.toNat == 31) = false by simp [hn], Bool.false_eq_true, ite_false,
      Vector.getElem?_eq_getElem lt]
    exact congrArg (fun x => (some x).getD 0) same

end IsaWitness.Std.Forms.Sve.Bytes
end
