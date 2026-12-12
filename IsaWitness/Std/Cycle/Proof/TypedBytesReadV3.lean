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

/-- Successful aggregate read, including both halves and the byte loop. -/
theorem read2_bytesV3 (data : DataLoadAcc acc) (va : BitVec 64) (size : Nat) (ispair : Bool)
    (hsz : SizeOK size) (hp : ispair = true → size = 8 ∨ size = 16)
    (ho : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va size = true) :
    BytesV3 W sX (VaRange false va size) (Mem_read__2 va size acc ispair false) := by
  have rd := v3_ms_read hw ha ram mem host wb hel rel data
  have rd0 := v3_ms_read0 hw ha ram mem host wb hel rel data
  have ord := fun h => ordered_alignment hsz hp (ho h)
  unfold Mem_read__2
  refine v3_draw (FrameOk.bind (FrameOk.occ 1640) FrameOk.undefConstraint) fun _ =>
    v3_draw (FrameOk.bind (FrameOk.occ 1641) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
    v3_false (align_gate ram mem hel rel (.inl data) va size _ ord) ?_
  dsimp only
  refine v3_congr Rel2.orF (v3_bind ?_ (fun _ => v3_false (endian_gate ram rel) (v3_pure _)))
  refine v3_ite _ (fun hc => ?_) fun _ => ?_
  · have hs : size = 16 := by simp at hc; omega
    have hal : IsAligned__1 va 8 = true := (Bool.and_eq_true_iff.mp hc).2
    have h8 : SizeOK 8 := by unfold SizeOK; decide
    obtain ⟨q1,q2⟩ := quantities_of_halves h8 (aligned_mod h8 hal)
    subst size
    refine v3_congr ?_ (v3_bind (v3_map _ (rd va _ _ _ h8 (fun _ => .inl rfl) q1 ord)) fun _ =>
      v3_bind (v3_map _ (rd _ _ _ _ h8 (fun _ => .inl rfl) q2 ord)) fun _ => v3_pure _)
    intro b
    exact (or_congr Iff.rfl (Rel2.orF b)).trans (Rel2.vaRange_halves false va 8 b)
  refine v3_before (Q := fun b => b = true → inQuantity16 va size)
    (quantity_gate va size hsz) fun lse he => ?_
  refine v3_ite _ (fun h => v3_map _ (rd va _ _ _ hsz hp (he h) ord)) fun _ => ?_
  refine v3_ite _ (fun hpa => ?_) fun np => ?_
  · obtain ⟨width, q1, q2⟩ := pair_quantities hp hpa
    refine v3_assert_bind _ _ fun _ =>
      v3_draw (FrameOk.bind (FrameOk.occ 1644) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
      v3_draw (FrameOk.bind (FrameOk.occ 1645) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
      v3_false order_gate ?_
    refine v3_congr Rel2.orF (v3_bind ?_ fun _ => v3_pure _)
    refine v3_ite _ (fun hc => by cases hc) fun _ => ?_
    refine v3_congr ?_ (v3_bind (v3_map _ (rd0 va _ _ width q1 ord)) fun _ =>
      v3_bind (v3_map _ (rd0 _ _ _ width q2 ord)) fun _ => v3_pure _)
    intro b
    have heq := hp (Bool.and_eq_true_iff.mp hpa).1
    have e := Rel2.half_add size (by omega)
    generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e ⊢
    subst e
    exact (or_congr Iff.rfl (Rel2.orF b)).trans (Rel2.vaRange_halves false va h b)
  refine v3_ite _ (fun h => v3_map _ (rd va _ _ _ hsz hp (full_quantity hsz h np) ord)) fun _ => ?_
  refine v3_assert_bind _ _ fun _ => v3_assert_bind _ _ fun _ =>
    v3_draw (FrameOk.bind (FrameOk.occ 1642) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
    v3_draw (FrameOk.bind (FrameOk.occ 1643) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
    v3_false (order_pair_gate ispair) ?_
  refine v3_ite _ (fun hc => by cases hc) fun _ => ?_
  refine v3_congr ?_ (v3_bind (rd0 va _ _ (.inl rfl) (quantity_of_byte _) ord) fun _ =>
    v3_draw devpage_frame fun _ =>
    v3_assert_bind _ _ fun _ =>
    v3_congr Rel2.orF (v3_bind (v3_forIn _ _ _ _ rfl (fun _ _ =>
      v3_congr Rel2.orF (v3_bind (rd0 _ _ _ (.inl rfl) (quantity_of_byte _)
        (fun o => by simp only [ord o, ite_self])) fun _ =>
      v3_draw (FrameOk.pureV _) fun _ => v3_pure _)) (fun _ _ _ _ _ h => by
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨rfl, _⟩ := pure_ok_elim h
      exact ⟨_, rfl⟩)) fun _ => v3_pure _))
  intro b
  have hs1 : 1 ≤ size := (size_bounds hsz).1
  have e : Sail.Int.toNatChecked ((size : Int) - 1) = size - 1 := by
    rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]; omega
  rw [← Rel2.vaRange_loop false va size hs1]
  simp only [e]
  exact Iff.rfl

end
end IsaWitness.Std.Leak.TypedMem
