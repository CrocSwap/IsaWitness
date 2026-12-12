/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVARel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVARel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVA
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge

/-!
# `DataMemRelease` (Rel2) at an all-fault state

If every EL0 release translation faults at the states a release-control clause ranges over (the release state's
memory, `RegsNear` registers) and its walk reads no GIC page, then no EL0 `MemSingle` read or write succeeds from a
state with the release state's registers and memory. A reach is then pure-only: it keeps registers, memory and the
event log, and `DataMemRelease` follows from `DataMemCtrl`. This is the shape of the GB10 non-vacuity witness.
-/

namespace IsaWitness.Std.Leak.Rel2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

public section

/-- Every EL0 release translation from the release state's memory and `RegsNear` registers faults, and its walk
reads no GIC page. -/
def AllFaultAt (s : State) : Prop :=
  ∀ (u : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (ad : AddressDescriptor) (m : State),
    u.mem = s.mem → RegsNear u s → acc.el = EL0 → isReleaseAccType acc →
    AArch64_TranslateAddress va acc aligned size u = .ok ad m →
    IsFault ad = true ∧ ∀ e ∈ eventDelta u m, ∀ pa n v k tag, e = .memRead pa n v k tag → pa >>> 16 ≠ GIC_BASE.toNat

end

private theorem lowEq_refl' (s : State) : LowEq (fun _ => False) s s :=
  ⟨UserContentRegsEq.refl s.regs, fun _ _ => rfl, rfl⟩

/-- At an all-fault state no EL0 release `MemSingle` read succeeds from the release state's registers and memory. -/
theorem memSingle_read_noOk_of_allFault {s : State} (hF : AllFaultAt s)
    (hmte : featureAt s.regs .FEAT_MTE2 = false)
    (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (aligned ispair : Bool) (u t : State)
    (v : BitVec (size * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (h1 : AArch64_MemSingle_read__1 va size acc aligned ispair u = .ok v t) : False := by
  unfold AArch64_MemSingle_read__1 at h1
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨hsz, hs1a⟩ := assert_ok_elim _ _ oa1; subst s1a
  obtain ⟨val0, s1b, ou1, h1⟩ := bind_ok_elim h1
  have hlqp_ubv : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel 1631) (Sail.Int.toNatChecked (size *i 8))) : SailM (BitVec (size * 8))) :=
    lqp_bind (lqp_occLabel 1631) fun lbl => lqp_map _ (lqp_choose_bv lbl _)
  obtain ⟨_, he1b, _, hr1b, _, hm1b, _, _⟩ := hlqp_ubv.ok (fun _ => False) u u s1b s1b val0 val0 (lowEq_refl' _) ou1 ou1
  obtain ⟨lse1, s1c, ol1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he1c, _, hr1c, _, hm1c, _, _⟩ :=
    (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()).ok (fun _ => False) s1b s1b s1c s1c lse1 lse1 (lowEq_refl' _) ol1 ol1
  dsimp only at h1
  obtain ⟨s1d, _, he1d, _, hr1d, hm1d, _, h1, _⟩ :=
    jp_lse_ok_elim
      (lqp_bind (LQPLeaf.ArmFull.Functions.AllInAlignedQuantity va size 16) fun w => lqp_assert w _)
      (lqp_assert _ _) (fun _ => False) s1c s1c t t v v (lowEq_refl' _) h1 h1
  obtain ⟨mte1, s1e, om1, h1⟩ := bind_ok_elim h1
  have hr1_d : s1d.regs = s.regs := hr1d.trans (hr1c.trans (hr1b.trans hr))
  have hm1_d : s1d.mem = s.mem := hm1d.trans (hm1c.trans (hm1b.trans hm))
  have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
    lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
  obtain ⟨_, he1e, _, hr1e, _, hm1e, _, _⟩ := hlqp_mte.ok (fun _ => False) s1d s1d s1e s1e mte1 mte1 (lowEq_refl' _) om1 om1
  have hmte1_false : mte1 = false := by
    obtain ⟨mb, u', omb, op⟩ := bind_ok_elim om1
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1_d]; exact hmte) omb
    obtain ⟨rfl, _⟩ := pure_ok_elim op; rfl
  subst hmte1_false
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨acc1', s1f, oa1', h1⟩ := bind_ok_elim h1
  obtain ⟨ha1', hs1f⟩ := pure_ok_elim oa1'; subst acc1'; subst s1f
  obtain ⟨ad1, s1g, ot1, h1⟩ := bind_ok_elim h1
  have hr1_e : s1e.regs = s.regs := hr1e.trans hr1_d
  have hm1_e : s1e.mem = s.mem := hm1e.trans hm1_d
  have hf := (hF s1e va acc aligned size ad1 s1g hm1_e (.inl hr1_e) hel hrelAcc ot1).1
  rw [hf] at h1; simp only [↓reduceIte] at h1
  obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
  exact (abort_noOk _ _ _ _ _ hab).elim

/-- At an all-fault state no EL0 release `MemSingle` write succeeds from the release state's registers and memory. -/
theorem memSingle_set_noOk_of_allFault {s : State} (hF : AllFaultAt s)
    (hmte : featureAt s.regs .FEAT_MTE2 = false)
    (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (aligned ispair : Bool) (v : BitVec (size * 8))
    (u t : State) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (h1 : AArch64_MemSingle_set__1 va size acc aligned ispair v u = .ok () t) : False := by
  unfold AArch64_MemSingle_set__1 at h1
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨hsz, hs1a⟩ := assert_ok_elim _ _ oa1; subst s1a
  obtain ⟨lse1, s1c, ol1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he1c, _, hr1c, _, hm1c, _, _⟩ :=
    (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()).ok (fun _ => False) u u s1c s1c lse1 lse1 (lowEq_refl' _) ol1 ol1
  dsimp only at h1
  obtain ⟨s1d, _, he1d, _, hr1d, hm1d, _, h1, _⟩ :=
    jp_lse_ok_elim
      (lqp_bind (LQPLeaf.ArmFull.Functions.AllInAlignedQuantity va size 16) fun w => lqp_assert w _)
      (lqp_assert _ _) (fun _ => False) s1c s1c t t () () (lowEq_refl' _) h1 h1
  obtain ⟨mte1, s1e, om1, h1⟩ := bind_ok_elim h1
  have hr1_d : s1d.regs = s.regs := hr1d.trans (hr1c.trans hr)
  have hm1_d : s1d.mem = s.mem := hm1d.trans (hm1c.trans hm)
  have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
    lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
  obtain ⟨_, he1e, _, hr1e, _, hm1e, _, _⟩ := hlqp_mte.ok (fun _ => False) s1d s1d s1e s1e mte1 mte1 (lowEq_refl' _) om1 om1
  have hmte1_false : mte1 = false := by
    obtain ⟨mb, u', omb, op⟩ := bind_ok_elim om1
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1_d]; exact hmte) omb
    obtain ⟨rfl, _⟩ := pure_ok_elim op; rfl
  subst hmte1_false
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨acc1', s1f, oa1', h1⟩ := bind_ok_elim h1
  obtain ⟨ha1', hs1f⟩ := pure_ok_elim oa1'; subst acc1'; subst s1f
  obtain ⟨ad1, s1g, ot1, h1⟩ := bind_ok_elim h1
  have hr1_e : s1e.regs = s.regs := hr1e.trans hr1_d
  have hm1_e : s1e.mem = s.mem := hm1e.trans hm1_d
  have hf := (hF s1e va acc aligned size ad1 s1g hm1_e (.inl hr1_e) hel hrelAcc ot1).1
  rw [hf] at h1; simp only [↓reduceIte] at h1
  obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
  exact (abort_noOk _ _ _ _ _ hab).elim

/-- At an all-fault state a reach from a state with the release state's registers and memory is pure-only. -/
theorem reach_frame_of_allFault {s : State} (hF : AllFaultAt s) (hmte : featureAt s.regs .FEAT_MTE2 = false)
    {a b : State} (hab : MemSingleReach a b) (hr : a.regs = s.regs) (hm : a.mem = s.mem) :
    b.regs = a.regs ∧ b.mem = a.mem ∧ b.events = a.events := by
  refine hab (fun a b => a.regs = s.regs → a.mem = s.mem → b.regs = a.regs ∧ b.mem = a.mem ∧ b.events = a.events)
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) ?_ hr hm
  intro x y z hxy ih hxr hxm
  rcases hxy with ⟨hyr, hym, hye⟩ | ⟨va, sz, acc, al, ip, v, hel, hra, h⟩ | ⟨va, sz, acc, al, ip, v, hel, hra, h⟩
  · obtain ⟨h1, h2, h3⟩ := ih (hyr.trans hxr) (hym.trans hxm)
    exact ⟨h1.trans hyr, h2.trans hym, h3.trans hye⟩
  · exact (memSingle_read_noOk_of_allFault hF hmte va sz acc al ip x y v hel hra hxr hxm h).elim
  · exact (memSingle_set_noOk_of_allFault hF hmte va sz acc al ip v x y hel hra hxr hxm h).elim

/-- The release controls depend on the state only through its registers and memory. -/
theorem DataMemCtrl.congr {s u : State} (h : DataMemCtrl s) (hr : u.regs = s.regs) (hm : u.mem = s.mem) :
    DataMemCtrl u := by
  have ts : TScope s := ⟨⟨h.tlbOff, h.rmeOff⟩, h.regimeEL20, h.mdeZero, h.hdeZero⟩
  have hreg := (tscope_of_regs_eq ts hr).2.1
  obtain ⟨c1, c2, _, rest⟩ := h
  unfold DataMemCtrl
  refine ⟨by rw [hr]; exact c1, by rw [hr]; exact c2, hreg, ?_⟩
  unfold RegsNear at *
  simp only [hr, hm]
  exact rest

public section

/-- **`DataMemRelease` (Rel2) at an all-fault state.** The release controls at `s` and an all-fault `s` give the
release predicate: every reach is pure-only, so the controls carry over and no reach writes any byte. -/
theorem dataMemRelease_of_allFault {s : State} (hc : DataMemCtrl s) (hF : AllFaultAt s) : DataMemRelease s := by
  have hmte := hc.mte2Off
  unfold DataMemRelease
  constructor
  · intro u hu
    obtain ⟨hr, hm, _⟩ := reach_frame_of_allFault hF hmte hu rfl rfl
    exact hc.congr hr hm
  · intro u1 u2 u3 h1 h2 _ pa hpa _
    obtain ⟨hr1, hm1, _⟩ := reach_frame_of_allFault hF hmte h1 rfl rfl
    obtain ⟨_, _, he2⟩ := reach_frame_of_allFault hF hmte h2 hr1 hm1
    have hnil : eventDelta u1 u2 = [] := by
      simp [eventDelta, he2]
    rw [hnil] at hpa
    simp [contentWrittenBytes] at hpa

/-- The GIC/UART clauses of the release controls hold at an all-fault state: no release translation there is
non-faulting, and the walk clause is part of `AllFaultAt`. -/
theorem noGic_of_allFault {s : State} (hF : AllFaultAt s) :
    (∀ (u : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
      (ad : AddressDescriptor) (m : State),
      u.mem = s.mem → RegsNear u s → acc.el = EL0 → isReleaseAccType acc →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m → IsFault ad = false → False) ∧
    (∀ (u : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
      (ad : AddressDescriptor) (m : State),
      u.mem = s.mem → RegsNear u s → acc.el = EL0 → isReleaseAccType acc →
      AArch64_TranslateAddress va acc aligned size u = .ok ad m →
      ∀ e ∈ eventDelta u m, ∀ pa n v k tag, e = .memRead pa n v k tag → pa >>> 16 ≠ GIC_BASE.toNat) :=
  by
  refine And.intro ?_ ?_
  · intro u va acc al sz ad m hm hr hel hra ht hnf
    exact Bool.false_ne_true (hnf.symm.trans (hF u va acc al sz ad m hm hr hel hra ht).1)
  · intro u va acc al sz ad m hm hr hel hra ht
    exact (hF u va acc al sz ad m hm hr hel hra ht).2

end

end IsaWitness.Std.Leak.Rel2
