/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.EsrTrace

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1: the cuts of an observed exception entry. Every intermediate state of `AArch64_TakeException`
along the
ordinary path, and the catch / end-of-instruction frame: the final state has the registers, memory
and tags `post5`
left. For the PC, PSTATE and SPSR value clauses. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem takeException_cuts_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off
    : Int) (s : State)
    (_hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) :
    ∃ (s2 u : State) (vo : Int) (u3 : State) (spsr : BitVec 64) (u3' : State) (rec' :
        ExceptionRecord)
      (u4 u5 u6 : State),
      s2.regs = s.regs ∧ MaybeZeroSVEUppers el s2 = .ok () u ∧
      voBlock el off u = .ok vo u3 ∧ spsrBlock el rec u3 = .ok spsr u3' ∧
      rec' = entryExc el rec (featureAt u.regs .FEAT_NV2) ∧
      seg4pre el rec' ret vo u3' = .ok () u4 ∧
      head5 el rec' ret off false false vo spsr u4 = .ok () u5 ∧
      post5 el rec' ret off false false vo spsr u5 = .ok () u6 ∧
      t.regs = u6.regs ∧ t.mem = u6.mem ∧ t.tags = u6.tags := by
  obtain ⟨s2, u, h2r, hmz, hs⟩ := h
  have hou : osec u = osec s := by
    have := mz_osec el s2; rw [hmz] at this; exact this.trans (by simp [osec, h2r])
  rw [seg2_vo] at hs
  obtain ⟨vo, u3, hvo, hs⟩ := bind_user hs (voBlock_noUser el off u)
  rw [seg3_spsr] at hs
  obtain ⟨spsr, u3', hsp, hs⟩ := bind_user hs (spsrBlock_noUser el rec u3)
  have hr3 : ecRead u3' = ecRead u := by
    have a1 := voBlock_ecRead el off u; rw [hvo] at a1
    have a2 := spsrBlock_ecRead el rec u3; rw [hsp] at a2
    exact a2.trans a1
  have hf3 : featureAt u3'.regs .FEAT_NV2 = featureAt u.regs .FEAT_NV2 := by
    have : u3'.regs.FeatureImpl = u.regs.FeatureImpl := congrArg (fun p => p.2.1) hr3
    simp only [featureAt, this]
  simp only [bind, EStateM.bind, pure, EStateM.pure, HaveNV2Ext, isFeatureImplemented_run] at hs
  obtain ⟨rec', hrec, hs⟩ : ∃ rec' : ExceptionRecord, rec' = entryExc el rec (featureAt u.regs
      .FEAT_NV2) ∧
      seg4 el rec' ret off false false vo spsr u3' = .error (.User e) t := ⟨_, by rw [← hf3]; rfl,
          hs⟩
  rw [seg4_split] at hs
  obtain ⟨_, u4, hpre, hs⟩ := bind_user hs (seg4pre_noUser el rec' ret vo u3')
  rw [seg5_split] at hs
  obtain ⟨_, u5, hh5, hs⟩ := bind_user hs (head5_noUser el rec' ret off vo spsr u4)
  obtain ⟨_, u6, hp5, hs⟩ := bind_user hs (post5_noUser el rec' ret off vo spsr u5)
  have ho6 : osec u6 = osec u := by
    have a1 := voBlock_osec el off u; rw [hvo] at a1
    have a2 := spsrBlock_osec el rec u3; rw [hsp] at a2
    have a3 := seg4pre_osec el rec' ret vo u3'; rw [hpre] at a3
    have a4 := head5_osec el rec' ret off vo spsr u4; rw [hh5] at a4
    have a5 := post5_osec el rec' ret off vo spsr u5; rw [hp5] at a5
    exact a5.trans (a4.trans (a3.trans (a2.trans a1)))
  have hq6 : (u6.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32 := by
    have : u6.regs.bank_BitVec_64 .OSECCR_EL1 = osec s := ho6.trans hou
    rw [this]; exact hq
  obtain ⟨hcn, hck⟩ := catch_quiet u6 hq6
  simp only [catchEoi] at hs
  rcases bind_error hs with hk | ⟨_, u7, hc7, heoi⟩
  · exact absurd hk (hcn e t)
  · have ht7 : t = u7 := by
      simp [EndOfInstruction, PreSail.sailThrow, sailThrow, throwThe, MonadExceptOf.throw,
        EStateM.throw] at heoi
      exact heoi.2.symm
    subst ht7
    have hk := hck t hc7
    simp only [rmt] at hk
    injection hk with k1 hk
    injection hk with k2 k3
    exact ⟨s2, u, vo, u3, spsr, u3', rec', u4, u5, u6, h2r, hmz, hvo, hsp, hrec, hpre, hh5, hp5, k1,
        k2, k3⟩

theorem takeException_cuts (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s
    : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ (s2 u : State) (vo : Int) (u3 : State) (spsr : BitVec 64) (u3' : State) (rec' :
        ExceptionRecord)
      (u4 u5 u6 : State),
      s2.regs = s.regs ∧ MaybeZeroSVEUppers el s2 = .ok () u ∧
      voBlock el off u = .ok vo u3 ∧ spsrBlock el rec u3 = .ok spsr u3' ∧
      rec' = entryExc el rec (featureAt u.regs .FEAT_NV2) ∧
      seg4pre el rec' ret vo u3' = .ok () u4 ∧
      head5 el rec' ret off false false vo spsr u4 = .ok () u5 ∧
      post5 el rec' ret off false false vo spsr u5 = .ok () u6 ∧
      t.regs = u6.regs ∧ t.mem = u6.mem ∧ t.tags = u6.tags :=
  takeException_cuts_of_segment el rec ret off s (hc.iesb) hq e t
    (takeException_seg2 el rec ret off s hc e t h)

end IsaWitness.Std.Exception
