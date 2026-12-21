/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.ReadContract.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.ByteRanges.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.UserStorePlan
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedBytesDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M1138
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedReadAggregateV3
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedBytesBind

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

theorem nonpair_order (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (hi : Bool) (w : BitVec (n * 8)) :
    Mem_set__2 va n acc false hi w = Mem_set__2 va n acc false false w := by
  simp only [Mem_set__2, Bool.false_and, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, pure_bind]

namespace WriteV2
private theorem half_add (size : Nat) (h : size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16) :
    Sail.Int.toNatChecked (Int.ediv (size : Int) 2) + Sail.Int.toNatChecked (Int.ediv (size : Int)
      2) = size := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem orF {P : VByte → Prop} (b : VByte) : (P b ∨ False) ↔ P b := ⟨fun h => h.elim id
  False.elim, Or.inl⟩

end WriteV2
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
namespace ReadContract
variable {D : State → Prop} (o : ReadContract D)
include o
set_option maxHeartbeats 1800000
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
include ram mem hel rel

theorem write2_bytes (data : ArchExport.Mem.Store.DataStoreAcc acc)
    (wr : ∀ (va : BitVec 64) (n : Nat) (al pair : Bool) (v : BitVec (n * 8)),
      SizeOK n → (pair = true → n = 8 ∨ n = 16) → inQuantity16 va n →
      ((acc.acqsc || acc.acqpc || acc.relsc) = true → al = true) →
      Bytes W sX (VaRange true va n) (AArch64_MemSingle_set__1 va n acc al pair v))
    (va : BitVec 64) (size : Nat) (ispair : Bool)
    (v : BitVec (size * 8))
    (hsz : SizeOK size) (hp : ispair = true → size = 8 ∨ size = 16)
    (ho : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va size = true) :
    Bytes W sX (VaRange true va size) (Mem_set__2 va size acc ispair false v) := by
  have wr0 (q : BitVec 64) (n : Nat) (al : Bool) (w : BitVec (n * 8))
      (width : SizeOK n) (hq : inQuantity16 q n)
      (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true) :
      Bytes W sX (VaRange true q n) (AArch64_MemSingle_set q n acc al w) := by
    unfold AArch64_MemSingle_set
    exact wr q n al false (Sail.BitVec.castWidth w) width (by simp) hq ord
  have ord := fun h => ordered_alignment hsz hp (ho h)
  unfold Mem_set__2
  refine vb_draw o (FrameOk.bind (FrameOk.occ 1646) FrameOk.undefConstraint) fun _ =>
    vb_draw o (FrameOk.bind (FrameOk.occ 1647) FrameOk.undefBool) fun _ =>
    vb_false o (o.align ram mem hel rel (.inr data) va size _ ord) ?_
  dsimp only
  refine vb_false o (o.endian ram rel) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine vb_ite _ (fun hc => ?_) fun _ => ?_
  · have hs : size = 16 := by simp at hc; omega
    have hal : IsAligned__1 va 8 = true := (Bool.and_eq_true_iff.mp hc).2
    have h8 : SizeOK 8 := by unfold SizeOK; decide
    obtain ⟨q1,q2⟩ := quantities_of_halves h8 (aligned_mod h8 hal)
    refine vb_assert_bind _ _ fun _ =>
      vb_draw o (FrameOk.bind (FrameOk.occ 1652) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun
        _ =>
      vb_draw o (FrameOk.bind (FrameOk.occ 1653) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun
        _ => ?_
    subst size
    refine vb_congr ?_ (vb_bind (wr va _ _ _ _ h8 (fun _ => .inl rfl) q1 ord) fun _ =>
      wr _ _ _ _ _ h8 (fun _ => .inl rfl) q2 ord)
    exact vaRange_halves true va 8
  refine vb_before o (Q := fun b => b = true → inQuantity16 va size)
    (quantity_gate va size hsz) fun lse he => ?_
  refine vb_ite _ (fun h => vb_assert_bind _ _ fun _ => wr va _ _ _ _ hsz hp (he h) ord) fun _ => ?_
  refine vb_ite _ (fun hpa => ?_) fun np => ?_
  · obtain ⟨width, q1, q2⟩ := pair_quantities hp hpa
    refine vb_assert_bind _ _ fun _ =>
      vb_draw o (FrameOk.bind (FrameOk.occ 1650) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun
        _ =>
      vb_draw o (FrameOk.bind (FrameOk.occ 1651) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun
        _ =>
      vb_assert_bind _ _ fun _ => vb_false o order_gate ?_
    refine vb_ite _ (fun hc => by cases hc) fun _ => vb_assert_bind _ _ fun _ => ?_
    refine vb_congr ?_ (vb_bind (wr va _ _ _ _ width (by simp) q1 ord) fun _ =>
      wr _ _ _ _ _ width (by simp) q2 ord)
    have heq := hp (Bool.and_eq_true_iff.mp hpa).1
    have e := WriteV2.half_add size (by omega)
    generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e ⊢
    subst e
    exact vaRange_halves true va h
  refine vb_ite _ (fun h => vb_assert_bind _ _ fun _ => wr va _ _ _ _ hsz hp
    (full_quantity hsz h np) ord) fun _ => ?_
  refine vb_assert_bind _ _ fun _ =>
    vb_draw o (FrameOk.bind (FrameOk.occ 1648) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _
      =>
    vb_draw o (FrameOk.bind (FrameOk.occ 1649) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _
      =>
    vb_false o (order_pair_gate ispair) ?_
  refine vb_ite _ (fun hc => by cases hc) fun _ => ?_
  refine vb_congr ?_ (vb_bind (wr0 va 1 _ _ (.inl rfl) (quantity_of_byte _) ord) fun _ =>
    vb_draw o devpage_frame fun _ =>
    vb_assert_bind _ _ fun _ =>
    vb_congr WriteV2.orF (vb_bind (vb_forIn _ () _ _ rfl (fun _ _ =>
      vb_congr WriteV2.orF (vb_bind (wr0 _ 1 _ _ (.inl rfl) (quantity_of_byte _)
        (fun o => by simp only [ord o, ite_self])) fun _ => vb_pure _))
      (fun _ _ _ _ _ h => by
        obtain ⟨_, _, _, h⟩ := bind_ok_elim h
        obtain ⟨rfl, _⟩ := pure_ok_elim h
        exact ⟨_, rfl⟩)) fun _ => vb_pure ()))
  intro b
  have hs1 : 1 ≤ size := (size_bounds hsz).1
  rw [← vaRange_loop true va size hs1]
  have e : ((size : Int) - 1) = ((size - 1 : Nat) : Int) := by omega
  simp only [e]
  exact Iff.rfl
end ReadContract
end IsaWitness.Std.Leak.TypedMem
