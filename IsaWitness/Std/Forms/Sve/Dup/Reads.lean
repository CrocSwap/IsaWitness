/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Dup.Body
public import IsaWitness.Std.Forms.Sve.Dup.Footprint
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Dup.Footprint
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import IsaWitness.Std.Model.Agree
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Base.Schema.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Dup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
open IsaWitness.Std.SveAccess
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem allBti : ∀ l ∈ BtiStep.btiReads, l ∈ reads := by
  intro l h; simp [reads, h]

private theorem allAccess : ∀ l ∈ accessReads, l ∈ reads := by
  intro l h; simp [reads, h]

private theorem allLength : ∀ l ∈ SimdReg.lengthReads, l ∈ reads := by
  intro l h; simp [reads, h]

private theorem setup {p : Prog} (h : p.Reads reads) :
    (testRegs streaming (lengthSetup true p) (lengthSetup false p)).Reads reads :=
  testRegs_reads (by simd_reads allAccess) (SimdReg.lengthSetup_reads allAccess true h)
    (SimdReg.lengthSetup_reads allAccess false h)

private theorem operand_reads (rn : BitVec 5) : ReadsRegs reads (operand rn) := by
  intro r r' h
  unfold operand
  by_cases hn : rn.toNat = 31
  · simp only [hn, ite_true]
    exact agree_SP_EL0 h (by simp [reads])
  · have lt : rn.toNat < 31 := by have := rn.isLt; omega
    have same := agree_gpr h ⟨rn.toNat,lt⟩ (by simp [reads])
    simp only [hn, ite_false, Vector.getElem?_eq_getElem lt]
    exact congrArg (fun x => (some x).getD 0) same

private theorem write_reads {n : Nat} (i : Fin 32) (v : BitVec n) : (Write.writeZ i v).Reads reads := by
  apply setup
  exact SimdReg.storeWith_reads i (by simp [reads, vectors]) (fun _ => v) (fun _ => n)
    (by intro r s h; rfl) (by intro r s h; rfl)

private theorem finish_reads (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) :
    (finish zd vl w rn).Reads reads :=
  .bump (.peek (operand_reads rn) fun _ => .choose fun _ => write_reads _ _)

theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads reads := by
  unfold body withVL
  apply setup
  apply Prog.Reads.peek
  · intro r r' h
    exact congrArg Int.toNat (SimdReg.lengthAt_reads allAccess allLength r r' h)
  intro vl
  unfold gate testRegs
  apply Prog.Reads.test
  · intro s t agrees
    have feature := agree_features agrees (allAccess _ (by decide))
    simp only [enabled, featureAt_congr feature]
  · exact EodCases.eodW_reads allBti _ (checkSVE_reads allAccess (finish_reads _ _ _ _))
  · exact EodCases.eodW_reads allBti _ (.raise (by intros; rfl))

end IsaWitness.Std.Forms.Sve.Dup
end
