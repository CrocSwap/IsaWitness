/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySError
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Trace

public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- The entry prefix reaches the model tail with the same registers and log. The synchronization
flag records whether the check still has to run after entry. -/
private theorem tail_log (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (hc : EntryCtx el s) (e : exception)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ (sync : Bool) (s2 : State), s2.regs = s.regs ∧ s2.events = s.events ∧
      takeTail el rec ret off sync s2 = .error (.User e) t := by
  have hEL : haveELB s.regs el = true := by
    have hq := hc.haveEL
    unfold Query at hq
    rw [haveEL_run] at hq
    injection hq
  have hH : haltedB s.regs = false := by
    have hq := hc.notHalted
    unfold Query at hq
    rw [halted_run] at hq
    injection hq
  obtain ⟨s1, h32, h1r, _, _, h1e⟩ := hc.targetA64
  have htx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0 := by
    rcases hc.noTx with hf | hd
    · exact Or.inl (query_feat _ _ _ hf)
    · exact Or.inr hd
  rw [takeException_runs_plan el rec ret off s s1 hEL h32 h1r hc.notBelow hH] at h
  obtain ⟨⟨before, sync⟩, u, hp, h⟩ := bind_user h (entrySyncPlan_noUser el s1)
  have planFrame := entrySyncPlan_rmte el s1
  rw [hp] at planFrame
  have hur : u.regs = s.regs := (congrArg Prod.fst planFrame).trans h1r
  have hue : u.events = s.events := (congrArg (fun q => q.2.2.2) planFrame).trans h1e
  have finish (b : Bool) (v : State) (hv : v.regs = s.regs)
      (he : v.events = s.events) (hr : afterSync el rec ret off b v = .error (.User e) t) :
      ∃ (sync : Bool) (s2 : State), s2.regs = s.regs ∧ s2.events = s.events ∧
        takeTail el rec ret off sync s2 = .error (.User e) t := by
    rw [afterSync_quiet el rec ret off b v (hv ▸ htx)] at hr
    exact ⟨b, v, hv, he, hr⟩
  cases before
  · exact finish sync u hur hue h
  · have huA64 : u.regs.PSTATE.nRW = 0#1 := hur ▸ hc.fromA64
    have hs := serror_preserves_of_a64 false u huA64
    change ((TakeUnmaskedPhysicalSErrorInterrupts false >>= fun _ => afterSync el rec ret off
             false) u) = _ at h
    obtain ⟨_, v, hsRun, h⟩ := bind_user h hs.1
    have hsFrame := hs.2
    rw [hsRun] at hsFrame
    exact finish false v ((congrArg Prod.fst hsFrame).trans hur)
        ((congrArg (fun q => q.2.2.2) hsFrame).trans hue) h

/-- A successful AArch64 entry has the same observed registers, memory, tags and events
as the ordinary segment ending without the final IESB check. -/
public theorem takeException_segment_log (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int)
    (s t : State) (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ s2 u w : State, s2.regs = s.regs ∧ s2.events = s.events ∧ MaybeZeroSVEUppers el s2 = .ok () u
        ∧
      seg2 el rec ret off false false u = .error (.User e) w ∧ rmte t = rmte w := by
  obtain ⟨sync, s2, hr, he, ht⟩ := tail_log el rec ret off s t hc e h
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
      exact ⟨s2, u, w, hr, he, hm, hw, htw⟩
    · cases ht
      exact absurd hm (mz_noUser el s2 _ _)
  · simp only [bind, EStateM.bind, err] at ht
    cases ht

end IsaWitness.Std.Exception.Iesb
