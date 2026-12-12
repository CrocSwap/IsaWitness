/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
public import IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVA
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak.Sve
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

private theorem frame {α : Type} {x : SailM α} {s t : State} {v : α}
    (h : x s = .ok v t) (l : LowEqPureAction x) :
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events := by
  obtain ⟨_, he, _, hr, _, hm, _⟩ := l.ok (fun _ => False) s s t t v v (lowEq_refl s) h h
  exact ⟨hr, hm, he⟩

private theorem quantity {s : State} (va : BitVec 64) (lse : featureAt s.regs .FEAT_LSE2 = true) :
    (do if (← HaveLSE2Ext ()) then AllInAlignedQuantity va (↑(1 : Nat)) 16
        else pure false : SailM Bool) s = .ok true s := by
  have q : Mem.Store.inQuantity16 va 1 :=
    Mem.Store.inQuantity16_of_aligned (Or.inl rfl) (by rw [Mem.Store.isAligned, Nat.mod_one]; rfl)
  unfold Mem.Store.inQuantity16 at q
  simp only [HaveLSE2Ext, Bind.bind, EStateM.bind, IsaWitness.Std.Exception.isFeatureImplemented_run,
    lse, ite_true, AllInAlignedQuantity, ArmFull.assert, PreSail.assert, Pure.pure, EStateM.pure, q]
  rfl

public theorem read_byte_single {va : BitVec 64} {acc : AccessDescriptor} {s t : State}
    {v : BitVec (1 * 8)} (lse : featureAt s.regs .FEAT_LSE2 = true)
    (h : Mem_read va 1 acc s = .ok v t) :
    ∃ u m w, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      AArch64_MemSingle_read__1 va 1 acc true false u = .ok w m ∧ t.events = m.events := by
  rw [Mem_read.eq_def] at h
  change (Sail.BitVec.castWidth <$> Mem_read__2 va 1 acc false false) s = .ok v t at h
  simp only [Functor.map, EStateM.map] at h
  cases hr : Mem_read__2 va 1 acc false false s with
  | error _ _ => rw [hr] at h; cases h
  | ok w t' =>
    rw [hr] at h
    cases h
    rw [Mem_read__2.eq_def] at hr
    obtain ⟨_, a, ha, hr⟩ := bind_ok_elim hr
    obtain ⟨ra, ma, ea⟩ := frame ha (lqp_bind (lqp_occLabel 1640) fun l => lqp_undefined_Constraint l)
    obtain ⟨_, b, hb, hr⟩ := bind_ok_elim hr
    obtain ⟨rb, mb, eb⟩ := frame hb (lqp_bind (lqp_occLabel 1641) fun l => lqp_map _ (lqp_choose_bv l _))
    have al := Mem.Store.isAligned1_of va 1 (by decide) (Nat.mod_one _)
    have nh : (acc.acctype == AccessType.AccessType_ASIMD && 1 == (16 : Nat) && IsAligned__1 va 8) = false := by simp
    simp only [Bool.false_eq_true, ↓reduceIte, al, Bool.not_true, pure_bind, nh] at hr
    obtain ⟨_, m, hm, hr⟩ := bind_ok_elim hr
    obtain ⟨_, post, he, hr⟩ := bind_ok_elim hr
    obtain ⟨_, _, ev⟩ := frame he (LQPLeaf.ArmFull.Functions.BigEndian _)
    obtain ⟨_, rfl⟩ := pure_ok_elim hr
    obtain ⟨_, mid, hq, hm⟩ := bind_ok_elim hm
    rw [quantity va (by rw [rb, ra]; exact lse)] at hq
    cases hq
    simp only [ite_true, Functor.map, EStateM.map] at hm
    cases ho : AArch64_MemSingle_read__1 va 1 acc true false b with
    | error _ _ => rw [ho] at hm; cases hm
    | ok x z =>
      rw [ho] at hm
      cases hm
      exact ⟨_, _, _, rb.trans ra, mb.trans ma, eb.trans ea, ho, ev⟩

public theorem write_byte_single {va : BitVec 64} {acc : AccessDescriptor} {s t : State}
    {v : BitVec (1 * 8)} (lse : featureAt s.regs .FEAT_LSE2 = true)
    (h : Mem_set va 1 acc v s = .ok () t) :
    ∃ u w, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      AArch64_MemSingle_set__1 va 1 acc true false w u = .ok () t := by
  rw [Mem_set.eq_def, Mem_set__2.eq_def] at h
  obtain ⟨_, a, ha, h⟩ := bind_ok_elim h
  obtain ⟨ra, ma, ea⟩ := frame ha (lqp_bind (lqp_occLabel 1646) fun l => lqp_undefined_Constraint l)
  obtain ⟨_, b, hb, h⟩ := bind_ok_elim h
  obtain ⟨rb, mb, eb⟩ := frame hb (lqp_bind (lqp_occLabel 1647) fun l => lqp_choose_bool l)
  have al := Mem.Store.isAligned1_of va 1 (by decide) (Nat.mod_one _)
  have nh : (acc.acctype == AccessType.AccessType_ASIMD && 1 == (16 : Nat) && IsAligned__1 va 8) = false := by simp
  simp only [Bool.false_eq_true, ↓reduceIte, al, Bool.not_true, pure_bind, nh] at h
  obtain ⟨_, c, hc, h⟩ := bind_ok_elim h
  obtain ⟨rc, mc, ec⟩ := frame hc (LQPLeaf.ArmFull.Functions.BigEndian _)
  obtain ⟨_, d, hd, h⟩ := bind_ok_elim h
  obtain ⟨rd, md, ed⟩ := frame hd (lqp_ite _ (fun _ => lqp_bind (lqp_assert _ _) fun _ => lqp_pure _)
    (fun _ => lqp_pure _))
  obtain ⟨_, mid, hq, h⟩ := bind_ok_elim h
  rw [quantity va (by rw [rd, rc, rb, ra]; exact lse)] at hq
  cases hq
  simp only [ite_true] at h
  obtain ⟨_, z, haz, h⟩ := bind_ok_elim h
  obtain ⟨_, rfl⟩ := assert_ok_elim _ _ haz
  exact ⟨_, _, rd.trans (rc.trans (rb.trans ra)), md.trans (mc.trans (mb.trans ma)),
    ed.trans (ec.trans (eb.trans ea)), h⟩
end IsaWitness.Std.Leak.Sve
