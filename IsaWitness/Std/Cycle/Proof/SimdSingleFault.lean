/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SimdPairFaultOrder
public import IsaWitness.Std.Forms.SimdFpImmediate.Witness
public import IsaWitness.Std.Forms.SimdFpUnsigned.Witness
public import IsaWitness.Std.Forms.SimdFpRegister
public import IsaWitness.Std.Forms.SimdFpLiteral
public import IsaWitness.Std.Forms.SimdFpOrdered
import all IsaWitness.Std.Forms.SimdFpImmediate.Decode.Defs
import all IsaWitness.Std.Forms.SimdFpUnsigned.Decode.Defs
import all IsaWitness.Std.Forms.SimdFpRegister.Defs
import all IsaWitness.Std.Forms.SimdFpLiteral.Defs
import all IsaWitness.Std.Forms.SimdFpOrdered.Defs
import all IsaWitness.Std.Forms.SimdFpImmediate.Witness
import all IsaWitness.Std.Forms.SimdFpUnsigned.Witness
import all IsaWitness.Std.Forms.SimdFpRegister
import all IsaWitness.Std.Forms.SimdFpLiteral
import all IsaWitness.Std.Forms.SimdFpOrdered
import all IsaWitness.Std.Kit.LoadStore.SIMDFP
import all IsaWitness.Std.Kit.LoadStore.SIMDFP.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPLoad.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPImmediate.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPRegister.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPOrdered.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPLiteral.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPPairStore.Defs
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.DirectErrorCall
import all IsaWitness.Std.Base.Schema.Defs

/-! # SimdSingleFault: the 13 SIMD&FP single register loads and stores are `CensusFaultForm`

Immediate (post, pre, unscaled), unsigned offset, register offset, literal and ordered (`LDAPUR`/`STLUR`):
UNDEFINED size checks, the FP/SIMD enable check, access descriptor and base register, then one memory
access, the register write or nothing, writeback and the SPE tail. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace FaultOrder

theorem simdSingleTail : FaultOrder speSIMDFPTail := closed.test write done

theorem simdSingleBase (first second : Nat) (op : MemOp) (rn : BitVec 5) (tc : Bool)
    (adjust : AccessDescriptor → AccessDescriptor) {k : AccessDescriptor → BitVec 64 → Prog}
    (h : ∀ a b, FaultOrder (k a b)) : FaultOrder (vectorMemoryBaseProg first second op rn tc adjust k) := by
  unfold vectorMemoryBaseProg accASIMDProg
  exact closed.bump (closed.bump (choice fun _ => skip (peek fun _ => base rn (h _))))

theorem simdSinglePrefix (first second : Nat) (op : MemOp) (rn : BitVec 5) (tc : Bool)
    {k : AccessDescriptor → BitVec 64 → Prog} (h : ∀ a b, FaultOrder (k a b)) :
    FaultOrder (vectorImmediatePrefix first second op rn tc k) := by
  unfold vectorImmediatePrefix
  exact fpen (simdSingleBase _ _ _ _ _ _ h)

theorem simdSingleLoadThen (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) {k : Prog} (hk : k.Calls [] ∧ k.Raises []) :
    FaultOrder (loadVectorThen size rt address acc k) := by
  unfold loadVectorThen
  exact call (fun _ h => h) (fun _ => trivial) fun _ => (writeThen rt _ hk).1

theorem simdSingleStoreThen (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) {k : Prog} (hk : FaultOrder k) :
    FaultOrder (storeVectorThen size rt address acc k) := by
  unfold storeVectorThen
  exact peek fun _ => call (fun _ h => h) (fun _ => trivial) fun _ => hk

theorem simdSingleLoad (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) : FaultOrder (loadVector size rt address acc) :=
  simdSingleLoadThen _ _ _ _ simdTail

theorem simdSingleStore (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) : FaultOrder (storeVector size rt address acc) :=
  simdSingleStoreThen _ _ _ _ simdSingleTail

theorem simdSingleSigned (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) :
    FaultOrder (signedVectorProg mode size load rn rt offset) := by
  unfold signedVectorProg
  exact simdSinglePrefix _ _ _ _ _ fun _ _ => guarded (simdSingleLoadThen _ _ _ _ (pairExit _ _ _).2)
    (simdSingleStoreThen _ _ _ _ (pairExit _ _ _).1)

theorem simdSingleRegister (size : VectorTransferSize) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32)
    (ext : ExtendType) (scaled : Bool) : FaultOrder (registerVectorProg size load rn rm rt ext scaled) := by
  unfold registerVectorProg
  exact peek fun _ => closed.bumps _ (simdSinglePrefix _ _ _ _ _ fun _ _ =>
    guarded (simdSingleLoad _ _ _ _) (simdSingleStore _ _ _ _))

theorem simdSingleOrdered (size : VectorTransferSize) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) : FaultOrder (orderedVectorProg size load rn rt offset) := by
  unfold orderedVectorProg
  exact adv (simdSingleBase _ _ _ _ _ _ fun _ _ => guarded (simdSingleLoad _ _ _ _) (simdSingleStore _ _ _ _))

theorem simdSingleLiteral (size : VectorPairSize) (rt : Fin 32) (offset : BitVec 64) :
    FaultOrder (vectorLiteralProg size rt offset) := by
  unfold vectorLiteralProg accASIMDProg
  exact peek fun _ => fpen (choice fun _ => skip (peek fun _ => simdSingleLoad _ _ _ _))

end FaultOrder

private theorem censusSimdSingle0 : CensusFaultForm Forms.SimdFpImmediate.LdrPost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpImmediate.LdrPost.exec Forms.SimdFpImmediate.LdrPost.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpImmediate.LdrPost.program v)
  unfold Forms.SimdFpImmediate.LdrPost.program
  unfold Forms.SimdFpImmediate.immediateProg
  split
  · exact FaultOrder.fail
  · exact FaultOrder.simdSingleSigned _ _ _ _ _ _

private theorem censusSimdSingle1 : CensusFaultForm Forms.SimdFpImmediate.LdrPre.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpImmediate.LdrPre.exec Forms.SimdFpImmediate.LdrPre.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpImmediate.LdrPre.program v)
  unfold Forms.SimdFpImmediate.LdrPre.program
  unfold Forms.SimdFpImmediate.immediateProg
  split
  · exact FaultOrder.fail
  · exact FaultOrder.simdSingleSigned _ _ _ _ _ _

private theorem censusSimdSingle2 : CensusFaultForm Forms.SimdFpImmediate.StrPost.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpImmediate.StrPost.exec Forms.SimdFpImmediate.StrPost.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpImmediate.StrPost.program v)
  unfold Forms.SimdFpImmediate.StrPost.program
  unfold Forms.SimdFpImmediate.immediateProg
  split
  · exact FaultOrder.fail
  · exact FaultOrder.simdSingleSigned _ _ _ _ _ _

private theorem censusSimdSingle3 : CensusFaultForm Forms.SimdFpImmediate.StrPre.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpImmediate.StrPre.exec Forms.SimdFpImmediate.StrPre.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpImmediate.StrPre.program v)
  unfold Forms.SimdFpImmediate.StrPre.program
  unfold Forms.SimdFpImmediate.immediateProg
  split
  · exact FaultOrder.fail
  · exact FaultOrder.simdSingleSigned _ _ _ _ _ _

private theorem censusSimdSingle4 : CensusFaultForm Forms.SimdFpImmediate.Ldur.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpImmediate.Ldur.exec Forms.SimdFpImmediate.Ldur.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpImmediate.Ldur.program v)
  unfold Forms.SimdFpImmediate.Ldur.program
  unfold Forms.SimdFpImmediate.immediateProg
  split
  · exact FaultOrder.fail
  · exact FaultOrder.simdSingleSigned _ _ _ _ _ _

private theorem censusSimdSingle5 : CensusFaultForm Forms.SimdFpImmediate.Stur.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpImmediate.Stur.exec Forms.SimdFpImmediate.Stur.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpImmediate.Stur.program v)
  unfold Forms.SimdFpImmediate.Stur.program
  unfold Forms.SimdFpImmediate.immediateProg
  split
  · exact FaultOrder.fail
  · exact FaultOrder.simdSingleSigned _ _ _ _ _ _

private theorem censusSimdSingle6 : CensusFaultForm Forms.SimdFpUnsigned.Ldr.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpUnsigned.Ldr.exec Forms.SimdFpUnsigned.Ldr.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpUnsigned.Ldr.program v)
  unfold Forms.SimdFpUnsigned.Ldr.program
  split
  · exact FaultOrder.fail
  · unfold ldrVectorUProg
    exact FaultOrder.simdSinglePrefix _ _ _ _ _ fun _ _ => FaultOrder.simdSingleLoad _ _ _ _

private theorem censusSimdSingle7 : CensusFaultForm Forms.SimdFpUnsigned.Str.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpUnsigned.Str.exec Forms.SimdFpUnsigned.Str.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpUnsigned.Str.program v)
  unfold Forms.SimdFpUnsigned.Str.program
  split
  · exact FaultOrder.fail
  · unfold strVectorUProg
    exact FaultOrder.simdSinglePrefix _ _ _ _ _ fun _ _ => FaultOrder.simdSingleStore _ _ _ _

private theorem censusSimdSingle8 : CensusFaultForm Forms.SimdFpRegister.Ldr.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpRegister.Ldr.exec Forms.SimdFpRegister.Ldr.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpRegister.Ldr.program v)
  unfold Forms.SimdFpRegister.Ldr.program
  unfold Forms.SimdFpRegister.registerProg
  split
  · exact FaultOrder.fail
  · exact FaultOrder.guarded FaultOrder.fail (FaultOrder.simdSingleRegister _ _ _ _ _ _ _)

private theorem censusSimdSingle9 : CensusFaultForm Forms.SimdFpRegister.Str.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpRegister.Str.exec Forms.SimdFpRegister.Str.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpRegister.Str.program v)
  unfold Forms.SimdFpRegister.Str.program
  unfold Forms.SimdFpRegister.registerProg
  split
  · exact FaultOrder.fail
  · exact FaultOrder.guarded FaultOrder.fail (FaultOrder.simdSingleRegister _ _ _ _ _ _ _)

private theorem censusSimdSingle10 : CensusFaultForm Forms.SimdFpLiteral.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpLiteral.exec Forms.SimdFpLiteral.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpLiteral.program v)
  unfold Forms.SimdFpLiteral.program
  split
  · exact FaultOrder.fail
  · exact FaultOrder.simdSingleLiteral _ _ _

private theorem censusSimdSingle11 : CensusFaultForm Forms.SimdFpOrdered.Ldapur.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpOrdered.Ldapur.exec Forms.SimdFpOrdered.Ldapur.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpOrdered.Ldapur.program v)
  unfold Forms.SimdFpOrdered.Ldapur.program
  unfold Forms.SimdFpOrdered.orderedProg
  split
  · exact FaultOrder.fail
  · exact FaultOrder.simdSingleOrdered _ _ _ _ _

private theorem censusSimdSingle12 : CensusFaultForm Forms.SimdFpOrdered.Stlur.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.SimdFpOrdered.Stlur.exec Forms.SimdFpOrdered.Stlur.form.seeIndex [] ?_⟩
  intro v
  change FaultOrder (Forms.SimdFpOrdered.Stlur.program v)
  unfold Forms.SimdFpOrdered.Stlur.program
  unfold Forms.SimdFpOrdered.orderedProg
  split
  · exact FaultOrder.fail
  · exact FaultOrder.simdSingleOrdered _ _ _ _ _

@[expose] noncomputable def formsSimdSingles : List Form :=
  [Forms.SimdFpImmediate.LdrPost.form,
   Forms.SimdFpImmediate.LdrPre.form,
   Forms.SimdFpImmediate.StrPost.form,
   Forms.SimdFpImmediate.StrPre.form,
   Forms.SimdFpImmediate.Ldur.form,
   Forms.SimdFpImmediate.Stur.form,
   Forms.SimdFpUnsigned.Ldr.form,
   Forms.SimdFpUnsigned.Str.form,
   Forms.SimdFpRegister.Ldr.form,
   Forms.SimdFpRegister.Str.form,
   Forms.SimdFpLiteral.form,
   Forms.SimdFpOrdered.Ldapur.form,
   Forms.SimdFpOrdered.Stlur.form]

theorem checkedSimdSingles : CheckedCensus formsSimdSingles := by
  refine CheckedCensus.cons Forms.SimdFpImmediate.LdrPost.witness rfl censusSimdSingle0 ?_
  refine CheckedCensus.cons Forms.SimdFpImmediate.LdrPre.witness rfl censusSimdSingle1 ?_
  refine CheckedCensus.cons Forms.SimdFpImmediate.StrPost.witness rfl censusSimdSingle2 ?_
  refine CheckedCensus.cons Forms.SimdFpImmediate.StrPre.witness rfl censusSimdSingle3 ?_
  refine CheckedCensus.cons Forms.SimdFpImmediate.Ldur.witness rfl censusSimdSingle4 ?_
  refine CheckedCensus.cons Forms.SimdFpImmediate.Stur.witness rfl censusSimdSingle5 ?_
  refine CheckedCensus.cons Forms.SimdFpUnsigned.Ldr.witness rfl censusSimdSingle6 ?_
  refine CheckedCensus.cons Forms.SimdFpUnsigned.Str.witness rfl censusSimdSingle7 ?_
  refine CheckedCensus.cons Forms.SimdFpRegister.Ldr.witness rfl censusSimdSingle8 ?_
  refine CheckedCensus.cons Forms.SimdFpRegister.Str.witness rfl censusSimdSingle9 ?_
  refine CheckedCensus.cons Forms.SimdFpLiteral.witness rfl censusSimdSingle10 ?_
  refine CheckedCensus.cons Forms.SimdFpOrdered.Ldapur.witness rfl censusSimdSingle11 ?_
  refine CheckedCensus.cons Forms.SimdFpOrdered.Stlur.witness rfl censusSimdSingle12 ?_
  exact CheckedCensus.nil

end
end IsaWitness.Std.Cycle.Proof
