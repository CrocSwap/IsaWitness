/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroPhysV3

/-! # D369/A26/D1046: `AArch64_DataMemZero` loop has empty V3 data trace & no SVE (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem bind_ok_elim_l {α β : Type} {x : SailM α} {k : α → SailM β}
    {s t : State} {b : β} (h : (x >>= k) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

private theorem pure_ok_elim_l {α : Type} {a v : α} {s t : State}
    (h : (Pure.pure a : SailM α) s = .ok v t) : v = a ∧ t = s := by
  simp only [Pure.pure, EStateM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

private theorem bind_ok_val_l {α β : Type} {x : SailM α} {k : α → SailM β}
    {s t : State} {b : β} (v : α) (h : (x >>= k) s = .ok b t)
    (hx : ∀ a u, x s = .ok a u → a = v ∧ u = s) : k v s = .ok b t := by
  obtain ⟨a, u, o, h'⟩ := bind_ok_elim_l h
  obtain ⟨rfl, rfl⟩ := hx a u o
  exact h'

private theorem haveMTE2Ext_false_l {s u : State} {a : Bool}
    (hmte : featureAt s.regs .FEAT_MTE2 = false) (h : HaveMTE2Ext () s = .ok a u) :
    a = false ∧ u = s := by
  rw [HaveMTE2Ext, feature_run, hmte] at h
  cases h; exact ⟨rfl, rfl⟩

private theorem haveTME_false_l {s u : State} {a : Bool}
    (htme : featureAt s.regs .FEAT_TME = false) (h : HaveTME () s = .ok a u) :
    a = false ∧ u = s := by
  rw [HaveTME, feature_run, htme] at h
  cases h; exact ⟨rfl, rfl⟩

private theorem physMemWrite_noFault_l (ad : AddressDescriptor) (acc : AccessDescriptor)
    (v : BitVec (8 * 1)) (s t : State) (ret : PhysMemRetStatus)
    (h : PhysMemWrite ad 1 acc none v s = .ok ret t) :
    IsFault__2 ret = false := by
  unfold PhysMemWrite at h; dsimp only at h
  split at h
  · next hc => simp at hc
  · split at h
    · obtain ⟨rfl, _⟩ := pure_ok_elim_l h; rfl
    · obtain ⟨w, u, o, h'⟩ := bind_ok_elim_l h
      obtain ⟨rfl, _⟩ := pure_ok_elim_l h'
      have hr := Mem.Store.sailMemWrite_run
        (write_request acc none 1 ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v))
        (Sail.BitVec.castWidth v) rfl s
      have ho : (PreSail.sail_mem_write _ : SailM _) s = .ok w u := o
      rw [hr] at ho; cases ho; rfl

/-- **ZeroLoopV3T**: on any returning `AArch64_DataMemZero` run with MTE2/TME off and a
quiet translation walk, the entire run is an event prefix with empty V3 trace and no SVE. -/
theorem dataMemZero_V3T (regval va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (hk : acc.acctype = .AccessType_DCZero)
    (s t : State)
    (hmte : featureAt s.regs .FEAT_MTE2 = false)
    (htme : featureAt s.regs .FEAT_TME = false)
    (hAbortNoOk : ∀ v f u1 u2, AArch64_Abort v f u1 ≠ .ok () u2)
    (hWalk : ∀ (ad : AddressDescriptor) (u : State),
      AArch64_TranslateAddress va acc true size (bumpState 1677 s) = .ok ad u →
      u.regs = s.regs ∧ EventsPrefixZva (bumpState 1677 s) u ∧
        dataVATraceV3 (eventDelta (bumpState 1677 s) u) = [] ∧
        NoSveDataZva (bumpState 1677 s) u)
    (hrun : AArch64_DataMemZero regval va acc size s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t := by
  let s1 := bumpState 1677 s
  have hr1 : s1.regs = s.regs := rfl
  have he1 : s1.events = s.events := rfl
  unfold AArch64_DataMemZero at hrun
  obtain ⟨_, u0, o0, h1⟩ := bind_ok_elim_l hrun
  have hs1 : u0 = s1 := by cases o0; rfl
  subst hs1
  obtain ⟨w2, s2, o2, h2⟩ := bind_ok_elim_l h1
  have o2' := bind_ok_val_l false o2 (fun _ _ hx => haveMTE2Ext_false_l (hr1 ▸ hmte) hx)
  obtain ⟨rfl, rfl⟩ := pure_ok_elim_l o2'
  obtain ⟨acc2, s3, o3, h3⟩ := bind_ok_elim_l h2
  have hs3 : acc2 = acc ∧ s3 = s1 := by
    split at o3
    · next hc => simp at hc
    · exact pure_ok_elim_l o3
  rw [hs3.1, hs3.2] at h3
  obtain ⟨w4, s4, o4, h4⟩ := bind_ok_elim_l h3
  have o4' := bind_ok_val_l false o4 (fun _ _ hx => haveMTE2Ext_false_l (hr1 ▸ hmte) hx)
  obtain ⟨rfl, rfl⟩ := pure_ok_elim_l o4'
  obtain ⟨acc3, s5, o5, h5⟩ := bind_ok_elim_l h4
  have hs5 : acc3 = acc ∧ s5 = s1 := by
    split at o5
    · next hc => simp at hc
    · exact pure_ok_elim_l o5
  rw [hs5.1, hs5.2] at h5
  obtain ⟨ad, s6, o6, h6⟩ := bind_ok_elim_l h5
  obtain ⟨hr6, hp6, hd6, hns6⟩ := hWalk ad s6 o6
  dsimp only at h6
  split at h6
  · exfalso
    obtain ⟨_, _, o7, _⟩ := bind_ok_elim_l h6
    obtain ⟨_, _, _, hab⟩ := bind_ok_elim_l o7
    split at hab <;> exact hAbortNoOk _ _ _ _ hab
  obtain ⟨w7, s8, o8, h8⟩ := bind_ok_elim_l h6
  obtain ⟨rfl, rfl⟩ := haveTME_false_l (hr6 ▸ htme) o8
  split at h8
  · next hc => simp at hc
  obtain ⟨pv, s10, o10, h10⟩ := bind_ok_elim_l h8
  obtain ⟨lv, s11, olv, o11⟩ := bind_ok_elim_l o10
  obtain ⟨_, hs10⟩ := pure_ok_elim_l o11
  rw [← hs10] at olv
  obtain ⟨_, hp10, hd10, hns10⟩ := dz_forInV3 _ _ _ s8.regs (fun _ _ u _ v hu hb => by
    obtain ⟨w11, u2, o11', hb2⟩ := bind_ok_elim_l hb
    have o11'' := bind_ok_val_l false o11' (fun _ _ hx =>
      haveMTE2Ext_false_l (by rw [hu, hr6]; exact hmte) hx)
    obtain ⟨rfl, rfl⟩ := pure_ok_elim_l o11''
    split at hb2
    · next hc => simp at hc
    obtain ⟨w14, u4, o14, hb4⟩ := bind_ok_elim_l hb2
    have hnf := physMemWrite_noFault_l _ _ _ _ _ _ o14
    obtain ⟨hr14, hp14, hd14, hns14⟩ := physMemWrite_dcZeroV3 _ _ _ hk _ _ _ o14
    split at hb4
    · next hc => rw [hnf] at hc; cases hc
    obtain ⟨_, u5, o15, hb5⟩ := bind_ok_elim_l hb4
    obtain ⟨_, rfl⟩ := pure_ok_elim_l o15
    obtain ⟨_, rfl⟩ := pure_ok_elim_l hb5
    exact ⟨hr14.trans hu, hp14, hd14, hns14⟩) s8 lv s10 rfl olv
  obtain ⟨_, rfl⟩ := pure_ok_elim_l h10
  have hdel : eventDelta s t = eventDelta s1 s8 ++ eventDelta s8 t := by
    rw [show eventDelta s t = eventDelta s1 t by simp [eventDelta, he1]]
    exact hp6.eventDelta_append hp10
  refine ⟨(EventsPrefixZva.of_eq he1).trans (hp6.trans hp10), ?_, ?_⟩
  · rw [hdel, show dataVATraceV3 (eventDelta s1 s8 ++ eventDelta s8 t) =
      dataVATraceV3 (eventDelta s1 s8) ++ dataVATraceV3 (eventDelta s8 t) by
      simp [dataVATraceV3, List.filterMap_append], hd6, hd10]; rfl
  · intro e he
    rw [hdel, List.mem_append] at he
    rcases he with h_a | h_b
    · exact hns6 e h_a
    · exact hns10 e h_b

end IsaWitness.Std.Leak
