/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbPrefix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySError
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

omit hMF in
noncomputable def catchSync : SailM Unit := do
  CheckExceptionCatch true
  TakeUnmaskedPhysicalSErrorInterrupts true
  EndOfInstruction ()

theorem seg5_split_sync (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int) (spsr : BitVec 64) :
    seg5 el rec ret off true false vo spsr =
      (head5 el rec ret off false false vo spsr >>= fun _ =>
        post5 el rec ret off false false vo spsr >>= fun _ => catchSync) := by
  simp only [seg5, head5, post5, catchSync, bind_assoc, pure_bind, ite_bind_eq, ite_true]

private theorem seg5_normalize_sync (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int) (spsr : BitVec 64) (u t : State) (e : exception) (hq : CatchQuiet u)
    (h : seg5 el rec ret off true false vo spsr u = .error (.User e) t) :
    ∃ t', seg5 el rec ret off false false vo spsr u = .error (.User e) t' ∧ rmte t = rmte t' := by
  rw [seg5_split_sync] at h
  obtain ⟨_, u5, hhead, h⟩ := bind_user h (head5_noUser el rec ret off vo spsr u)
  obtain ⟨_, v, hpost, hv⟩ := bind_user h (post5_noUser el rec ret off vo spsr u5)
  have hH := head5_osec el rec ret off vo spsr u
  have hP := post5_osec el rec ret off vo spsr u5
  rw [hhead] at hH
  rw [hpost] at hP
  have hqv : (osec v).extractLsb' 0 32 = 0#32 := by
    change osec v = osec u5 at hP
    change osec u5 = osec u at hH
    rw [hP, hH]
    exact hq
  obtain ⟨hc, hcatchFrame⟩ := catch_quiet v hqv
  change ((CheckExceptionCatch true >>= fun _ =>
     TakeUnmaskedPhysicalSErrorInterrupts true >>= fun _ => EndOfInstruction ()) v) = _ at hv
  obtain ⟨_, w, hcatch, hsync⟩ := bind_user hv hc
  have hnormal : seg5 el rec ret off false false vo spsr u = .error (.User (.Error_ExceptionTaken
      ())) w := by
    rw [seg5_split]
    simp only [catchEoi, bind, EStateM.bind, hhead, hpost, hcatch]
    try rfl
  have hn : w.regs.PSTATE.nRW = 0#1 := by
    have hw := congrArg Prod.fst (hcatchFrame w hcatch)
    change w.regs = v.regs at hw
    obtain ⟨_, _, hp, _, _⟩ := head5_vals el rec ret off false vo spsr u u5 hhead
    obtain ⟨_, hnrw, _, _, _⟩ := bank_of_pV el v u5 (post5_pV el rec ret off vo spsr u5 () v hpost)
    rw [hw, hnrw, hp]
  obtain ⟨_, w', hserror, hend⟩ := bind_user hsync (serror_preserves_of_a64 true w hn).1
  have hm := (serror_preserves_of_a64 true w hn).2
  rw [hserror] at hm
  simp only [EndOfInstruction, PreSail.sailThrow, sailThrow, EStateM.throw,
      EStateM.Result.error.injEq,
    Sail.Error.User.injEq] at hend
  obtain ⟨rfl, rfl⟩ := hend
  exact ⟨w, hnormal, hm⟩

theorem seg2_normalize_sync (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (sync : Bool) (u t : State) (e : exception) (hq : CatchQuiet u)
    (h : seg2 el rec ret off sync false u = .error (.User e) t) :
    ∃ t', seg2 el rec ret off false false u = .error (.User e) t' ∧ rmte t = rmte t' := by
  cases sync
  · exact ⟨t, h, rfl⟩
  rw [seg2_vo] at h
  obtain ⟨vo, u3, hvo, h⟩ := bind_user h (voBlock_noUser el off u)
  rw [seg3_spsr] at h
  obtain ⟨spsr, u3', hsp, h⟩ := bind_user h (spsrBlock_noUser el rec u3)
  let rec' := entryExc el rec (featureAt u3'.regs .FEAT_NV2)
  simp only [bind, EStateM.bind, pure, EStateM.pure, HaveNV2Ext, isFeatureImplemented_run] at h
  change seg4 el rec' ret off true false vo spsr u3' = _ at h
  rw [seg4_split] at h
  obtain ⟨_, u4, hpre, h⟩ := bind_user h (seg4pre_noUser el rec' ret vo u3')
  have h4 : osec u4 = osec u := by
    have a := voBlock_osec el off u
    have b := spsrBlock_osec el rec u3
    have c := seg4pre_osec el rec' ret vo u3'
    rw [hvo] at a
    rw [hsp] at b
    rw [hpre] at c
    exact c.trans (b.trans a)
  have hq4 : CatchQuiet u4 := by
    change (osec u4).extractLsb' 0 32 = 0#32
    rw [h4]
    exact hq
  obtain ⟨t', h5, ht⟩ := seg5_normalize_sync el rec' ret off vo spsr u4 t e hq4 h
  refine ⟨t', ?_, ht⟩
  rw [seg2_vo]
  simp only [bind, EStateM.bind, hvo]
  rw [seg3_spsr]
  simp only [bind, EStateM.bind, hsp, pure, EStateM.pure, HaveNV2Ext, isFeatureImplemented_run]
  change seg4 el rec' ret off false false vo spsr u3' = _
  rw [seg4_split]
  simp only [bind, EStateM.bind, hpre]
  exact h5

/-- A successful AArch64 entry has the same observed registers, memory, tags and events
as the ordinary segment ending without the final IESB check. -/
public theorem takeException_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off
    : Int)
    (s t : State) (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ s2 u w : State, s2.regs = s.regs ∧ MaybeZeroSVEUppers el s2 = .ok () u ∧
      seg2 el rec ret off false false u = .error (.User e) w ∧ rmte t = rmte w := by
  obtain ⟨sync, s2, hr, ht⟩ := takeException_tail el rec ret off s t hc e h
  have hn : s2.regs.PSTATE.nRW = 0#1 := hr ▸ hc.fromA64
  rw [takeTail_unfold] at ht
  rcases usingAArch32_nrw0 s2 hn with hA64 | ⟨msg, err⟩
  · simp only [bind, EStateM.bind, hA64, pure, EStateM.pure, Bool.false_eq_true, ite_false] at ht
    rcases hm : MaybeZeroSVEUppers el s2 with ⟨⟨⟩, u⟩ | ⟨err, u⟩ <;> rw [hm] at ht
    · have ho := mz_osec el s2
      rw [hm] at ho
      change osec u = osec s2 at ho
      have hqU : CatchQuiet u := by
        change (osec u).extractLsb' 0 32 = 0#32
        rw [ho]
        simpa only [CatchQuiet, osec, hr] using hq
      obtain ⟨w, hw, htw⟩ := seg2_normalize_sync el rec ret off sync u t e hqU ht
      exact ⟨s2, u, w, hr, hm, hw, htw⟩
    · cases ht
      exact absurd hm (mz_noUser el s2 _ _)
  · simp only [bind, EStateM.bind, err] at ht
    cases ht

end IsaWitness.Std.Exception.Iesb
