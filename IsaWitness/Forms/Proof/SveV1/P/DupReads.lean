/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.DupData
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

theorem setupReads {ls : List Loc} (incl : ∀ l ∈ Cntd.reads, l ∈ ls) {p : Prog}
    (h : p.Reads ls) :
    (testRegs streaming (lengthSetup true p) (lengthSetup false p)).Reads ls := by
  have sub : ∀ l ∈ accessReads, l ∈ Cntd.reads := list_sub_of_all rfl
  have allAccess : ∀ l ∈ accessReads, l ∈ ls := fun l h => incl l (sub l h)
  exact testRegs_reads (by simd_reads allAccess) (SimdReg.lengthSetup_reads allAccess true h)
    (SimdReg.lengthSetup_reads allAccess false h)

theorem vlReads {ls : List Loc} (incl : ∀ l ∈ Cntd.reads, l ∈ ls) (p : Nat → Prog)
    (h : ∀ n, (p n).Reads ls) : (withVL p).Reads ls := by
  have sub : ∀ l ∈ accessReads, l ∈ Cntd.reads := list_sub_of_all rfl
  have subL : ∀ l ∈ SimdReg.lengthReads, l ∈ Cntd.reads := list_sub_of_all rfl
  apply setupReads incl
  refine .peek (fun r r' hr => ?_) h
  exact congrArg Int.toNat (SimdReg.lengthAt_reads (fun l hl => incl l (sub l hl))
    (fun l hl => incl l (subL l hl)) r r' hr)

namespace Dup
open IsaWitness.Std.SveV1.Dup

private theorem incl : ∀ l ∈ Cntd.reads, l ∈ readSet := by
  intro l h
  simp [readSet, h]

private theorem operandReads (rn : BitVec 5) : ReadsRegs readSet (operand rn) := by
  intro r r' h
  unfold operand
  by_cases hn : rn.toNat = 31
  · simp only [hn, ite_true]
    exact agree_SP_EL0 h (by simp [readSet])
  · have lt : rn.toNat < 31 := by have := rn.isLt; omega
    have same := agree_gpr h ⟨rn.toNat,lt⟩ (by simp [readSet])
    simp only [hn, ite_false, Vector.getElem?_eq_getElem lt]
    exact congrArg (fun x => (some x).getD 0) same

private theorem writeReads {n : Nat} (i : Fin 32) (v : BitVec n) : (writeZ i v).Reads readSet := by
  apply setupReads incl
  exact SimdReg.storeWith_reads i (by simp [readSet, vectors]) (fun _ => v) (fun _ => n)
    (by intro r s h; rfl) (by intro r s h; rfl)

theorem reads : program.Every (·.Reads program.reads) := by
  intro c hc real inst x
  have both (b : Bool) : (BtiStep.decodePrefix 1441 [] (body b x)).Reads readSet := by
    apply BtiStep.prefix_reads
    apply vlReads incl
    intro n
    apply sveBody_reads b (finish (destination x) n (width x) x.rn) incl
    exact .bump (.peek (operandReads x.rn) fun _ => .choose fun _ => writeReads _ _)
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true

end Dup
end IsaWitness.Forms.Impl.Forms.Sve
