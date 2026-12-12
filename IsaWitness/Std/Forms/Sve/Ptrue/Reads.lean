/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ptrue.Body
public import IsaWitness.Std.Forms.Sve.Ptrue.Footprint
import all IsaWitness.Std.Forms.Sve.Ptrue.Body
import all IsaWitness.Std.Forms.Sve.Ptrue.Footprint
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Base.Schema.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Ptrue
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

private theorem write_reads {n : Nat} (i : Fin 16) (v : BitVec n) : (Write.writeP i v).Reads reads := by
  apply setup
  refine .choose (fun z => .setRegs ?_ .done)
  intro s t r r' _ h l hl
  simp only [List.mem_singleton] at hl
  subst l
  have hm : Loc.p i ∈ reads := by simp [reads, predicates]
  have same : r._P[i] = r'._P[i] := by
    have hp := congrArg (fun rs : Regs => rs._P[i]) (h _ hm)
    simpa [Loc.copy] using hp
  simp [Write.updateP, Loc.copy, same]

private theorem finish_reads (pd : Fin 16) (vl w : Nat) (pat : BitVec 5) :
    (finish pd vl w pat).Reads reads := by
  unfold finish
  apply setup
  exact .bump (.choose fun _ => write_reads _ _)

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

end IsaWitness.Std.Forms.Sve.Ptrue
end
