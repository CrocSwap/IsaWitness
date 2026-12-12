module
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
theorem read2_bytes (data : DataLoadAcc acc) (va : BitVec 64) (size : Nat) (ispair : Bool)
    (hsz : SizeOK size) (hp : ispair = true → size = 8 ∨ size = 16)
    (ho : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va size = true) :
    Bytes W sX (VaRange false va size) (Mem_read__2 va size acc ispair false) := by
  have rd := vb_ms_read hw ha ram mem host wb hel rel data
  have rd0 := vb_ms_read0 hw ha ram mem host wb hel rel data
  have ord := fun h => ordered_alignment hsz hp (ho h)
  unfold Mem_read__2
  refine vb_draw (FrameOk.bind (FrameOk.occ 1640) FrameOk.undefConstraint) fun _ =>
    vb_draw (FrameOk.bind (FrameOk.occ 1641) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
    vb_false (align_gate ram mem hel rel (.inl data) va size _ ord) ?_
  dsimp only
  refine vb_congr Rel2.orF (vb_bind ?_ (fun _ => vb_false (endian_gate ram rel) (vb_pure _)))
  refine vb_ite _ (fun hc => ?_) fun _ => ?_
  · have hs : size = 16 := by simp at hc; omega
    have hal : IsAligned__1 va 8 = true := (Bool.and_eq_true_iff.mp hc).2
    have h8 : SizeOK 8 := by unfold SizeOK; decide
    obtain ⟨q1,q2⟩ := quantities_of_halves h8 (aligned_mod h8 hal)
    subst size
    refine vb_congr ?_ (vb_bind (vb_map _ (rd va _ _ _ h8 (fun _ => .inl rfl) q1 ord)) fun _ =>
      vb_bind (vb_map _ (rd _ _ _ _ h8 (fun _ => .inl rfl) q2 ord)) fun _ => vb_pure _)
    intro b
    exact (or_congr Iff.rfl (Rel2.orF b)).trans (Rel2.vaRange_halves false va 8 b)
  refine vb_before (Q := fun b => b = true → inQuantity16 va size)
    (quantity_gate va size hsz) fun lse he => ?_
  refine vb_ite _ (fun h => vb_map _ (rd va _ _ _ hsz hp (he h) ord)) fun _ => ?_
  refine vb_ite _ (fun hpa => ?_) fun np => ?_
  · obtain ⟨width, q1, q2⟩ := pair_quantities hp hpa
    refine vb_assert_bind _ _ fun _ =>
      vb_draw (FrameOk.bind (FrameOk.occ 1644) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
      vb_draw (FrameOk.bind (FrameOk.occ 1645) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
      vb_false order_gate ?_
    refine vb_congr Rel2.orF (vb_bind ?_ fun _ => vb_pure _)
    refine vb_ite _ (fun hc => by cases hc) fun _ => ?_
    refine vb_congr ?_ (vb_bind (vb_map _ (rd0 va _ _ width q1 ord)) fun _ =>
      vb_bind (vb_map _ (rd0 _ _ _ width q2 ord)) fun _ => vb_pure _)
    intro b
    have heq := hp (Bool.and_eq_true_iff.mp hpa).1
    have e := Rel2.half_add size (by omega)
    generalize Sail.Int.toNatChecked (Int.ediv (size : Int) 2) = h at e ⊢
    subst e
    exact (or_congr Iff.rfl (Rel2.orF b)).trans (Rel2.vaRange_halves false va h b)
  refine vb_ite _ (fun h => vb_map _ (rd va _ _ _ hsz hp (full_quantity hsz h np) ord)) fun _ => ?_
  refine vb_assert_bind _ _ fun _ => vb_assert_bind _ _ fun _ =>
    vb_draw (FrameOk.bind (FrameOk.occ 1642) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
    vb_draw (FrameOk.bind (FrameOk.occ 1643) fun l => FrameOk.map _ (FrameOk.undefBvAt l _)) fun _ =>
    vb_false (order_pair_gate ispair) ?_
  refine vb_ite _ (fun hc => by cases hc) fun _ => ?_
  refine vb_congr ?_ (vb_bind (rd0 va _ _ (.inl rfl) (quantity_of_byte _) ord) fun _ =>
    vb_draw devpage_frame fun _ =>
    vb_assert_bind _ _ fun _ =>
    vb_congr Rel2.orF (vb_bind (vb_forIn _ _ _ _ rfl (fun _ _ =>
      vb_congr Rel2.orF (vb_bind (rd0 _ _ _ (.inl rfl) (quantity_of_byte _)
        (fun o => by simp only [ord o, ite_self])) fun _ =>
      vb_draw (FrameOk.pureV _) fun _ => vb_pure _)) (fun _ _ _ _ _ h => by
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨rfl, _⟩ := pure_ok_elim h
      exact ⟨_, rfl⟩)) fun _ => vb_pure _))
  intro b
  have hs1 : 1 ≤ size := (size_bounds hsz).1
  have e : Sail.Int.toNatChecked ((size : Int) - 1) = size - 1 := by
    rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]; omega
  rw [← Rel2.vaRange_loop false va size hs1]
  simp only [e]
  exact Iff.rfl

end
end IsaWitness.Std.Leak.TypedMem
