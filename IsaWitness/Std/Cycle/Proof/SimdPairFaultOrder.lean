/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.PairFaultOrder
public import IsaWitness.Std.Forms.SimdFpPair.Witness
import all IsaWitness.Std.Forms.SimdFpPair.Decode.Defs
import all IsaWitness.Std.Forms.SimdFpPair.Witness
import all IsaWitness.Std.Kit.LoadStore.SIMDFPPair.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPPairLoad.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPPairStore.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFP
import all IsaWitness.Std.Kit.LoadStore.Sequence
import all IsaWitness.Std.Kit.LoadStore.PairOverlap.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.DirectErrorCall
import all IsaWitness.Std.Base.Schema.Defs

open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Forms.SimdFpPair
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace FaultOrder

private theorem tailClosed (k : Prog) : ControlClosed (fun p =>
    FaultOrder (p.thenProg k) ∧ (p.thenProg k).Calls [] ∧ (p.thenProg k).Raises []) where
  test a b := ⟨closed.test a.1 b.1, .test a.2.1 b.2.1, .test a.2.2 b.2.2⟩
  bump a := ⟨closed.bump a.1, .bump a.2.1, .bump a.2.2⟩

theorem writeThen {n : Nat} (i : Fin 32) (value : Regs → BitVec n) {k : Prog}
    (h : k.Calls [] ∧ k.Raises []) :
    FaultOrder ((SimdReg.writeV i value).thenProg k) ∧
      ((SimdReg.writeV i value).thenProg k).Calls [] ∧ ((SimdReg.writeV i value).thenProg k).Raises [] := by
  apply (tailClosed k).test
  · apply lengthSetup (tailClosed k) true
    apply askEnabled (tailClosed k)
    intro _
    exact ⟨choice fun _ => afterWrite h, .choose fun _ => .setRegs h.1, .choose fun _ => .setRegs h.2⟩
  · apply lengthSetup (tailClosed k) false
    apply askEnabled (tailClosed k)
    intro _
    exact ⟨choice fun _ => afterWrite h, .choose fun _ => .setRegs h.1, .choose fun _ => .setRegs h.2⟩

theorem simdTail : speSIMDFPTail.Calls [] ∧ speSIMDFPTail.Raises [] :=
  ⟨.test (.setRegs .done) .done, .test (.setRegs .done) .done⟩

theorem pairExit (mode : VectorPairAddressing) (rn : BitVec 5) (addr : BitVec 64) :
    FaultOrder (vectorPairExit mode rn addr) ∧
    (vectorPairExit mode rn addr).Calls [] ∧ (vectorPairExit mode rn addr).Raises [] := by
  unfold vectorPairExit
  split
  · split <;> exact ⟨afterWrite simdTail, .setRegs simdTail.1, .setRegs simdTail.2⟩
  · exact ⟨closed.test write done, simdTail⟩

theorem vectorPrefix (mode : VectorPairAddressing) (op : MemOp) (rn : BitVec 5)
    {k : AccessDescriptor → BitVec 64 → Prog} (h : ∀ a b, FaultOrder (k a b)) :
    FaultOrder (pairPrefix mode op rn k) :=
  fpen (closed.bumps _ (choice fun _ => skip (peek fun a => base rn (h a))))

theorem vectorLoad (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (off : BitVec 64) (unk : Bool) :
    FaultOrder (ldrVectorPairProg mode size rn rt rt2 off unk) := by
  unfold ldrVectorPairProg
  apply vectorPrefix
  intro a addr
  unfold readVectorPair
  refine call (fun _ h => h) (fun _ => trivial) fun left =>
    call (fun _ h => h) (fun _ => trivial) fun right => ?_
  have both (v w : BitVec size.transfer.bits) :
      FaultOrder (writeVectorPair rt rt2 v w (vectorPairExit mode rn (addr + off))) :=
    (writeThen rt (fun _ => v) (writeThen rt2 (fun _ => w) (pairExit _ _ _).2).2).1
  unfold pairUnknown
  split
  · exact choice fun v => choice (both v)
  · exact both left right

theorem vectorStore (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (off : BitVec 64) :
    FaultOrder (strVectorPairProg mode size rn rt rt2 off) := by
  unfold strVectorPairProg
  apply vectorPrefix
  intro a addr
  unfold storeVectorPair
  exact peek fun _ => peek fun _ => call (fun _ h => h) (fun _ => trivial) fun _ =>
    call (fun _ h => h) (fun _ => trivial) fun _ => (pairExit mode rn (addr + off)).1

theorem vectorPairDecode (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5)
    (imm : BitVec 7) (opc : BitVec 2) (bti : Bool) :
    FaultOrder (pairDecodeProg mode rn rt rt2 imm opc bti) := by
  unfold pairDecodeProg
  split
  · exact eod bti fail
  · rename_i size _
    have branch (act : PairAction) : FaultOrder (match act with
      | .transfer u => EodCases.eodW bti (ldrVectorPairProg mode size rn (pairRegister rt)
          (pairRegister rt2) (pairOffset size imm) u)
      | .undefined => EodCases.eodW bti (.raise fun _ => .Error_Undefined ())
      | .stop => EodCases.eodW bti (.raise fun _ => .Error_ExceptionTaken ())) := by
      cases act
      · exact eod bti (vectorLoad _ _ _ _ _ _ _)
      · exact eod bti fail
      · exact eod bti fail
    unfold LdstKit.pairOverlap
    split
    · exact choice fun v => branch (pairAction v)
    · exact branch (.transfer false)

end FaultOrder

private theorem censusLdnp : CensusFaultForm Ldnp.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Ldnp.program Ldnp.form.seeIndex [] ?_⟩
  exact fun _ _ => FaultOrder.vectorPairDecode _ _ _ _ _ _ _

private theorem censusStnp : CensusFaultForm Stnp.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Stnp.exec Stnp.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Stnp.program v)
  unfold Stnp.program
  split
  · exact FaultOrder.fail
  · apply FaultOrder.vectorStore

private theorem censusLdpOffset : CensusFaultForm LdpOffset.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases LdpOffset.program LdpOffset.form.seeIndex [] ?_⟩
  exact fun _ _ => FaultOrder.vectorPairDecode _ _ _ _ _ _ _

private theorem censusLdpPost : CensusFaultForm LdpPost.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases LdpPost.program LdpPost.form.seeIndex [] ?_⟩
  exact fun _ _ => FaultOrder.vectorPairDecode _ _ _ _ _ _ _

private theorem censusLdpPre : CensusFaultForm LdpPre.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases LdpPre.program LdpPre.form.seeIndex [] ?_⟩
  exact fun _ _ => FaultOrder.vectorPairDecode _ _ _ _ _ _ _

private theorem censusStpOffset : CensusFaultForm StpOffset.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases StpOffset.exec StpOffset.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (StpOffset.program v)
  unfold StpOffset.program
  split
  · exact FaultOrder.fail
  · apply FaultOrder.vectorStore

private theorem censusStpPost : CensusFaultForm StpPost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases StpPost.exec StpPost.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (StpPost.program v)
  unfold StpPost.program
  split
  · exact FaultOrder.fail
  · apply FaultOrder.vectorStore

private theorem censusStpPre : CensusFaultForm StpPre.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases StpPre.exec StpPre.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (StpPre.program v)
  unfold StpPre.program
  split
  · exact FaultOrder.fail
  · apply FaultOrder.vectorStore

@[expose] noncomputable def formsSimdPairs : List Form :=
  [Ldnp.form,
   Stnp.form,
   LdpOffset.form,
   LdpPost.form,
   LdpPre.form,
   StpOffset.form,
   StpPost.form,
   StpPre.form]

theorem checkedSimdPairs : CheckedCensus formsSimdPairs := by
  refine CheckedCensus.cons Ldnp.witness rfl censusLdnp ?_
  refine CheckedCensus.cons Stnp.witness rfl censusStnp ?_
  refine CheckedCensus.cons LdpOffset.witness rfl censusLdpOffset ?_
  refine CheckedCensus.cons LdpPost.witness rfl censusLdpPost ?_
  refine CheckedCensus.cons LdpPre.witness rfl censusLdpPre ?_
  refine CheckedCensus.cons StpOffset.witness rfl censusStpOffset ?_
  refine CheckedCensus.cons StpPost.witness rfl censusStpPost ?_
  refine CheckedCensus.cons StpPre.witness rfl censusStpPre ?_
  exact CheckedCensus.nil

end
end IsaWitness.Std.Cycle.Proof
