/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1NonMem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysFrames.F03
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkNoExplicit
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleTranslateAux
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Oracle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Descriptor
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.MPAM
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Kit.SysTableCore
import IsaWitness.Std.Model.Closure.Core.Defs
import IsaWitness.Std.Kit.LoadStore.RegOffset
import IsaWitness.Std.Arch.Exception.Feat
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NoSveTraceEq
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveWalkAddress
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1DcZva
import all IsaWitness.Std.UserView.Leak.Internal.Leak.WalkEventV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.DataVATraceV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV3

/-! # D369/A26: the actual `AArch64_DataMemZero` loop has an empty V3 trace

Under `DataMemRelease`, a DCZero `AArch64_DataMemZero` run that returns has an empty V3 data trace and no SVE data
event (`dataMemZero_V3`):
- the translation's events are walk events (`translateAddress_walkEventV3`), outside GIC (`noGicWalk`), so they
  carry no V3 data
- each byte of the loop is a byte-sized DCZero `PhysMemWrite`, which carries no V3 data (as in `ZeroPhysV3`)
- the V2 trace is empty too (`dataMemZero_zs`), so the traces agree and `NoSveData` follows -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

private theorem v3nil_of_each : ∀ (L : List Event), (∀ e ∈ L, dataVATraceV3 [e] = []) → dataVATraceV3 L = []
  | [], _ => rfl
  | e :: L, h => by
    rw [show e :: L = [e] ++ L from rfl, dataVATraceV3_append, h e (by simp),
      v3nil_of_each L (fun x hx => h x (by simp [hx]))]
    rfl

/-- **One DCZero byte, V3**: registers kept, empty V3 trace, no SVE data event. -/
private theorem byteV3 (ad : AddressDescriptor) (acc : AccessDescriptor) (v : BitVec (8 * 1))
    (hk : acc.acctype = .AccessType_DCZero) (s t : State) (ret : PhysMemRetStatus)
    (h : PhysMemWrite ad 1 acc none v s = .ok ret t) :
    t.regs = s.regs ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveData s t := by
  suffices H : t.regs = s.regs ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      dataVATraceV2 (eventDelta s t) = [] by
    exact ⟨H.1, H.2.1, H.2.2.1, noSveData_of_traceEq (H.2.2.1.trans H.2.2.2.symm)⟩
  unfold PhysMemWrite at h
  dsimp only at h
  split at h
  · next hc => simp at hc
  · split at h
    · obtain ⟨_, ht⟩ := pure_ok_elim h
      rw [ht]
      exact ⟨rfl, EventsPrefix.refl _, by simp [eventDelta, dataVATraceV3],
        by simp [eventDelta, dataVATraceV2_nil]⟩
    · obtain ⟨w, u, o, h'⟩ := bind_ok_elim h
      obtain ⟨_, ht⟩ := pure_ok_elim h'
      rw [ht]
      let req := write_request acc none 1 ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v)
      have hr := Mem.Store.sailMemWrite_run req (Sail.BitVec.castWidth v) rfl s
      have ho : (PreSail.sail_mem_write req : SailM _) s = .ok w u := o
      rw [hr] at ho
      cases ho
      let ev : Event := .memWrite req.pa.toNat 1 (req.va.map (·.toNat)) req.access_kind req.value req.tag
      have ha : (s.events.push ev).toList = s.events.toList ++ [ev] := by simp
      refine ⟨rfl, EventsPrefix.of_append ha, ?_, ?_⟩
      · rw [eventDelta_of_append ha]
        simp [ev, req, dataVATraceV3, write_request, AccessDescriptor_to_Access_kind, hk, isExplicitV3]
      · rw [eventDelta_of_append ha]
        simp [ev, req, dataVATraceV2, write_request, AccessDescriptor_to_Access_kind, hk, isExplicitV2]

/-- **The zeroing loop, V3**: registers fixed, empty V3 trace, no SVE data event. -/
private theorem loopV3 {β : Type} (range : IntRange) (init : β) (body : Int → β → SailM (ForInStep β))
    (R : Regs)
    (hb : ∀ i b s r t, s.regs = R → body i b s = .ok r t →
      t.regs = R ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = []) :
    ∀ s b' t, s.regs = R → forIn range init body s = .ok b' t →
      t.regs = R ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  intro s b' t hs hrun
  change IntRange.forIn'.loop range (fun i _ b => body i b) init range.start _ s = .ok b' t at hrun
  suffices ∀ (b : β) (idx : Int) (al : _) (s : State), s.regs = R →
      IntRange.forIn'.loop range (fun i _ b => body i b) b idx al s = .ok b' t →
      t.regs = R ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] from
    this init range.start _ s hs hrun
  intro b idx al
  induction b, idx, al using IntRange.forIn'.loop.induct range with
  | case1 b idx al mem ih =>
    intro s hs hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem] at hr
    obtain ⟨st, u, hst, hc⟩ := bind_ok_elim hr
    obtain ⟨hru, hpu, du⟩ := hb idx b s st u hs hst
    cases st with
    | done a =>
      obtain ⟨_, ht⟩ := pure_ok_elim hc
      rw [ht]
      exact ⟨hru, hpu, du⟩
    | yield a =>
      obtain ⟨hrt, hpt, dt⟩ := ih a u hru hc
      refine ⟨hrt, hpu.trans hpt, ?_⟩
      rw [hpu.eventDelta_append hpt, dataVATraceV3_append, du, dt]
      rfl
  | case2 b idx al out =>
    intro s hs hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at hr
    obtain ⟨_, ht⟩ := pure_ok_elim hr
    rw [ht]
    exact ⟨hs, EventsPrefix.refl _, by simp [eventDelta, dataVATraceV3]⟩

public section

/-- **The DataMemZero loop, V3**: event prefix, empty V3 trace and no SVE data event. -/
theorem dataMemZero_V3 (s0 : State) (hrel : DataMemRelease s0) (regval va : BitVec 64)
    (acc : AccessDescriptor) (size : Int) (hk : acc.acctype = .AccessType_DCZero) (hel : acc.el = EL0)
    (s t : State) (hr : s.regs = s0.regs) (hm : s.mem = s0.mem)
    (h : AArch64_DataMemZero regval va acc size s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveData s t := by
  have hv2 := (dataMemZero_zs s0 hrel regval va acc size hk hel s t hr hm h).2
  suffices H : dataVATraceV3 (eventDelta s t) = [] from
    ⟨(dataMemZero_zs s0 hrel regval va acc size hk hel s t hr hm h).1, H,
      noSveData_of_traceEq (H.trans hv2.symm)⟩
  have hmte : featureAt s.regs .FEAT_MTE2 = false := by rw [hr]; exact hrel.ctrl.mte2Off
  unfold AArch64_DataMemZero at h
  obtain ⟨ms, s1, o1, h1⟩ := bind_ok_elim h
  obtain ⟨_, he1, _, hr1, _, hm1, _, _⟩ :=
    (lqp_bind (lqp_occLabel 1677) fun l => lqp_undefined_PhysMemRetStatus l).ok (fun _ => False) s s s1 s1 ms ms
      (lowEq_refl_local _ s) o1 o1
  obtain ⟨w1, s2, o2, h2⟩ := bind_ok_elim h1
  have o2' := bind_ok_val false o2 (fun a u hx => haveMTE2Ext_false (by rw [hr1]; exact hmte) hx)
  obtain ⟨hw1, hs2⟩ := pure_ok_elim o2'
  subst hw1
  rw [hs2] at h2
  obtain ⟨acc2, s3, o3, h3⟩ := bind_ok_elim h2
  have hs3 : acc2 = acc ∧ s3 = s1 := by
    split at o3
    · next hc => simp at hc
    · exact pure_ok_elim o3
  rw [hs3.1, hs3.2] at h3
  obtain ⟨w4, s4, o4, h4⟩ := bind_ok_elim h3
  have o4' := bind_ok_val false o4 (fun a u hx => haveMTE2Ext_false (by rw [hr1]; exact hmte) hx)
  obtain ⟨hw4, hs4⟩ := pure_ok_elim o4'
  subst hw4
  rw [hs4] at h4
  obtain ⟨acc3, s5, o5, h5⟩ := bind_ok_elim h4
  have hs5 : acc3 = acc ∧ s5 = s1 := by
    split at o5
    · next hc => simp at hc
    · exact pure_ok_elim o5
  rw [hs5.1, hs5.2] at h5
  obtain ⟨ad, s6, o6, h6⟩ := bind_ok_elim h5
  have hr5 : s1.regs = s0.regs := hr1.trans hr
  have hm5 : s1.mem = s0.mem := hm1.trans hm
  have hts : TScope s1 := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr5
  obtain ⟨hp6, hw6⟩ := translateAddress_walkEventV3 va acc true size hel s1 s6 ad
    hts.1.1 hts.1.2 hts.2.1 hts.2.2.1 hts.2.2.2 o6
  have hng := hrel.ctrl.noGicWalk s1 va acc true size ad s6 hm5 hel o6
  have hd6 : dataVATraceV3 (eventDelta s1 s6) = [] := by
    apply v3nil_of_each
    intro e he
    rcases hw6 e he with hg | h1
    · exfalso
      cases e <;> first | exact hg | exact hng _ he _ _ _ _ _ rfl hg
    · exact h1
  have hfi6 : s6.regs.FeatureImpl = s0.regs.FeatureImpl :=
    (translateAddress_preservesReleaseCtrl va acc true size o6).1.trans (congrArg Regs.FeatureImpl hr5)
  dsimp only at h6
  split at h6
  · exfalso
    obtain ⟨_, _, o7, _⟩ := bind_ok_elim h6
    obtain ⟨_, _, _, hab⟩ := bind_ok_elim o7
    split at hab <;> exact abort_noOk _ _ _ _ _ hab
  obtain ⟨w7, s8, o8, h8⟩ := bind_ok_elim h6
  obtain ⟨hw7, hs8⟩ := haveTME_false (by rw [featureAt_congr hfi6]; exact hrel.ctrl.tmeOff) o8
  subst hw7
  rw [hs8] at h8
  try dsimp only at h8
  split at h8
  · next hc => simp at hc
  have h9 := h8
  try dsimp only at h9
  obtain ⟨pv, s10, o10, h10⟩ := bind_ok_elim h9
  obtain ⟨lv, s11, olv, o11⟩ := bind_ok_elim o10
  obtain ⟨_, hs10⟩ := pure_ok_elim o11
  rw [← hs10] at olv
  obtain ⟨_, hp10, hd10⟩ := loopV3 _ _ _ s6.regs (fun i b u r v hu hb => by
      obtain ⟨w11, u2, o11', hb2⟩ := bind_ok_elim hb
      have o11'' := bind_ok_val false o11' (fun a u' hx =>
        haveMTE2Ext_false (by rw [hu, featureAt_congr hfi6]; exact hrel.ctrl.mte2Off) hx)
      obtain ⟨hw11, hu2⟩ := pure_ok_elim o11''
      subst hw11
      rw [hu2] at hb2
      split at hb2
      · next hc => simp at hc
      obtain ⟨w14, u4, o14, hb4⟩ := bind_ok_elim hb2
      obtain ⟨hret, -, -, -⟩ := physMemWrite_dcZero _ _ _ hk _ _ _ o14
      obtain ⟨hr14, hp14, hd14, -⟩ := byteV3 _ _ _ hk _ _ _ o14
      subst hret
      split at hb4
      · next hc => exact absurd hc (by decide)
      obtain ⟨_, u5, o15, hb5⟩ := bind_ok_elim hb4
      obtain ⟨_, hu5⟩ := pure_ok_elim o15
      rw [hu5] at hb5
      obtain ⟨_, hv⟩ := pure_ok_elim hb5
      rw [hv]
      exact ⟨hr14.trans hu, hp14, hd14⟩) s6 lv s10 rfl olv
  obtain ⟨_, ht⟩ := pure_ok_elim h10
  rw [ht]
  have hdel : eventDelta s s10 = eventDelta s1 s6 ++ eventDelta s6 s10 := by
    rw [show eventDelta s s10 = eventDelta s1 s10 by simp [eventDelta, he1]]
    exact hp6.eventDelta_append hp10
  rw [hdel, dataVATraceV3_append, hd6, hd10]
  rfl

end
end IsaWitness.Std.Leak
