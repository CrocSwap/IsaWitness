/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.WhileloData
public import IsaWitness.Forms.Proof.SveV1.P.PtrueReads
import IsaWitness.Forms.Common.Data3
import IsaWitness.Forms.Kit.Reads
import IsaWitness.Forms.Table.SveV1.AccessGate

public section
namespace IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.Forms.Table.SveV1.AccessGate
open IsaWitness.Forms.Impl.SimdAccess IsaWitness.Forms.Impl.SimdLength
open IsaWitness.Forms.Kit.Reads
set_option autoImplicit false
set_option maxHeartbeats 900000


namespace Whilelo
open IsaWitness.Std.SveV1.Whilelo

private theorem incl : ∀ l ∈ Cntd.reads, l ∈ readSet := by
  intro l h
  simp [readSet, h]

private theorem operand_reads (r : Nat) (idx : BitVec 5) : ReadsRegs readSet (operand r idx) := by
  intro a b h
  unfold operand
  by_cases hn : idx.toNat = 31
  · simp [hn]
  · have lt : idx.toNat < 31 := by have := idx.isLt; omega
    have same := agree_gpr h ⟨idx.toNat,lt⟩ (by simp [readSet])
    simp only [hn, ite_false, Vector.getElem?_eq_getElem lt]
    exact congrArg (fun x => BitVec.setWidth r ((some x).getD 0)) same

private theorem finish_reads (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) :
    (finish pd vl w r rn rm).Reads readSet := by
  unfold finish
  refine .peek (operand_reads r rn) fun _ => .peek (operand_reads r rm) fun _ =>
    .choose fun _ => .skip (by intros; rfl) ?_
  unfold commit
  refine .setRegs ?_ (writePReads incl _ _ (by simp [readSet, predicates]))
  intro s t a b _ _ l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

theorem reads : program.Every (·.Reads program.reads) := by
  intro c hc real inst x
  have both (b : Bool) : (BtiStep.decodePrefix 1256 [] (body b x)).Reads readSet := by
    apply BtiStep.prefix_reads
    apply vlReads incl
    intro n
    apply sveBody_reads b (finish (destination x) n (width x) (rsize x) x.rn x.rm) incl
    exact finish_reads _ _ _ _ _ _
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true

end Whilelo
end IsaWitness.Forms.Impl.Forms.Sve
