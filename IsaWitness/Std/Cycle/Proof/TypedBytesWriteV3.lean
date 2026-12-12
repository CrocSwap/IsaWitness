module
public import IsaWitness.Std.Cycle.Proof.TypedBytesAccessV3
public import IsaWitness.Std.Cycle.Proof.TypedBytesQuantities
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
public import IsaWitness.Std.Cycle.Proof.TypedBytesBind
public import IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
public import IsaWitness.Std.Cycle.Proof.S3TypedSingle
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemQuantities
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge

import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1MemRel2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
set_option maxHeartbeats 1800000
public section
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
include hw ha ram mem host wb hel rel

/-- Successful low-first aggregate write, including both halves and the byte loop. -/
theorem write2_bytesV3 (data : DataStoreAcc acc) (va : BitVec 64) (size : Nat) (ispair : Bool)
    (v : BitVec (size * 8))
    (hsz : SizeOK size) (hp : ispair = true → size = 8 ∨ size = 16)
    (ho : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va size = true) :
    BytesV3 W sX (VaRange true va size) (Mem_set__2 va size acc ispair false v) := by
  have wr := v3_ms_write hw ha ram mem host wb hel rel data
  have wr0 := v3_ms_write0 hw ha ram mem host wb hel rel data
  have ord := fun h => ordered_alignment hsz hp (ho h)
  unfold Mem_set__2
  refine v3_draw (FrameOk.bind (FrameOk.occ 1646) FrameOk.undefConstraint) fun _ =>
    v3_draw (FrameOk.bind (FrameOk.occ 1647) FrameOk.undefBool) fun _ =>
    v3_false (align_gate ram mem hel rel (.inr data) va size _ ord) ?_
  dsimp only
  refine v3_false (endian_gate ram rel) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine v3_ite _ (fun hc => ?_) fun _ => ?_
  · have hs : size = 16 := by simp at hc; omega
    have hal : IsAligned__1 va 8 = true := (Bool.and_eq_true_iff.mp hc).2
    have h8 : SizeOK 8 := by unfold SizeOK; decide
    obtain ⟨q1,q2⟩ := quantities_of_halves h8 (aligned_mod h8 hal)
    refine v3_assert_bind _ _ fun _ =>
      v3_draw (FrameOk.bind (FrameOk.occ 1652) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
      v3_draw (FrameOk.bind (FrameOk.occ 1653) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ => ?_
    subst size
    refine v3_congr ?_ (v3_bind (wr va _ _ _ _ h8 (fun _ => .inl rfl) q1 ord) fun _ =>
      wr _ _ _ _ _ h8 (fun _ => .inl rfl) q2 ord)
    exact Rel2.vaRange_halves true va 8
  refine v3_before (Q := fun b => b = true → inQuantity16 va size)
    (quantity_gate va size hsz) fun lse he => ?_
  refine v3_ite _ (fun h => v3_assert_bind _ _ fun _ => wr va _ _ _ _ hsz hp (he h) ord) fun _ => ?_
  refine v3_ite _ (fun hpa => ?_) fun np => ?_
  · obtain ⟨width, q1, q2⟩ := pair_quantities hp hpa
    refine v3_assert_bind _ _ fun _ =>
      v3_draw (FrameOk.bind (FrameOk.occ 1650) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
      v3_draw (FrameOk.bind (FrameOk.occ 1651) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
      v3_assert_bind _ _ fun _ => v3_false order_gate ?_
    refine v3_ite _ (fun hc => by cases hc) fun _ => v3_assert_bind _ _ fun _ => ?_
    refine v3_congr ?_ (v3_bind (wr va _ _ _ _ width (by simp) q1 ord) fun _ =>
      wr _ _ _ _ _ width (by simp) q2 ord)
    have heq := hp (Bool.and_eq_true_iff.mp hpa).1
    have e := Rel2.half_add size (by omega)
    generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e ⊢
    subst e
    exact Rel2.vaRange_halves true va h
  refine v3_ite _ (fun h => v3_assert_bind _ _ fun _ => wr va _ _ _ _ hsz hp
    (full_quantity hsz h np) ord) fun _ => ?_
  refine v3_assert_bind _ _ fun _ =>
    v3_draw (FrameOk.bind (FrameOk.occ 1648) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
    v3_draw (FrameOk.bind (FrameOk.occ 1649) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
    v3_false (order_pair_gate ispair) ?_
  refine v3_ite _ (fun hc => by cases hc) fun _ => ?_
  refine v3_congr ?_ (v3_bind (wr0 va 1 _ _ (.inl rfl) (quantity_of_byte _) ord) fun _ =>
    v3_draw devpage_frame fun _ =>
    v3_assert_bind _ _ fun _ =>
    v3_congr Rel2.orF (v3_bind (v3_forIn _ () _ _ rfl (fun _ _ =>
      v3_congr Rel2.orF (v3_bind (wr0 _ 1 _ _ (.inl rfl) (quantity_of_byte _)
        (fun o => by simp only [ord o, ite_self])) fun _ => v3_pure _))
      (fun _ _ _ _ _ h => by
        obtain ⟨_, _, _, h⟩ := bind_ok_elim h
        obtain ⟨rfl, _⟩ := pure_ok_elim h
        exact ⟨_, rfl⟩)) fun _ => v3_pure ()))
  intro b
  have hs1 : 1 ≤ size := (size_bounds hsz).1
  rw [← Rel2.vaRange_loop true va size hs1]
  have e : ((size : Int) - 1) = ((size - 1 : Nat) : Int) := by omega
  simp only [e]
  exact Iff.rfl

end
end IsaWitness.Std.Leak.TypedMem
