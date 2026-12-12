/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.DcConstruct
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NoSveTraceEq
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysFrames.F03

/-! # D369/A26: cache descriptor construction is quiet in V3

The DC/IC cache descriptor construction (`NewAccDesc k` with the cache record's operation fields) keeps the
event log on success (`sysFrame_newAccDesc`). So it has an empty event delta, an empty V3 data trace, no V3
run bytes and no SVE data event (`cacheDesc_quiet`). At an actual `ExecInvW` state it returns (`dcConstruct`), so
the construction there carries all of `dcConstruct`'s facts together with these (`dcConstruct_quiet`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Regime IsaWitness.Std.Mem IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

private theorem bind_ok_elim' {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

private theorem v3nil_of_events_eq {s t : State} (h : t.events = s.events) :
    dataVATraceV3 (eventDelta s t) = [] := by
  have e : eventDelta s t = [] := by simp [eventDelta, h]
  rw [e]
  have h2 := congrArg List.length (dataVATraceV3_append [] [])
  simp only [List.nil_append, List.length_append] at h2
  exact List.length_eq_zero_iff.mp (by omega)

public section

/-- **Cache descriptor construction, V3 quiet** (any access type and cache record, success path). -/
theorem cacheDesc_quiet (k : AccessType) (cr : CacheRecord) (s t : State) (acc : AccessDescriptor)
    (h : (NewAccDesc k >>= fun a => pure { a with
      cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope }) s = .ok acc t) :
    t.events = s.events ∧ EventsPrefix s t ∧ eventDelta s t = [] ∧
      dataVATraceV3 (eventDelta s t) = [] ∧ runBytesV3 s t = [] ∧ NoSveData s t := by
  obtain ⟨a, u, hn, hp⟩ := bind_ok_elim' h
  have hu : u.events = s.events := congrArg (fun p => p.2.2.1) (sysFrame_newAccDesc k s a u hn)
  have ht : t = u := by
    simp only [Pure.pure, EStateM.pure] at hp
    cases hp; rfl
  subst ht
  have hd : eventDelta s t = [] := by simp [eventDelta, hu]
  have hv := v3nil_of_events_eq hu
  refine ⟨hu, EventsPrefix.of_append (δ := []) (by simp [hu]), hd, hv, ?_, ?_⟩
  · simp [runBytesV3, hv, traceBytes]
  · intro e he
    rw [hd] at he
    cases he

/-- **At an actual `ExecInvW` state**: the construction returns, with `dcConstruct`'s facts, and is V3 quiet. -/
theorem dcConstruct_quiet {W : Footprint} {sX s : State} (hC : GapCtx W sX) (hs : ExecInvW W sX s)
    (va : BitVec 64) (cr : CacheRecord) (k : AccessType) (hk : k = .AccessType_DC ∨ k = .AccessType_IC) :
    ∃ acc t c, (NewAccDesc k >>= fun a => pure { a with
      cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope }) s = .ok acc t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ DcScope t va acc c ∧
      acc.acctype = k ∧ acc.write = false ∧
      t.events = s.events ∧ dataVATraceV3 (eventDelta s t) = [] ∧ runBytesV3 s t = [] ∧ NoSveData s t := by
  obtain ⟨acc, t, c, hrun, hr, hm, htg, hsc, hak, hw⟩ := dcConstruct hC hs va cr k hk
  obtain ⟨he, -, -, hv, hb, hn⟩ := cacheDesc_quiet k cr s t acc hrun
  exact ⟨acc, t, c, hrun, hr, hm, htg, hsc, hak, hw, he, hv, hb, hn⟩

end
end IsaWitness.Std.Cycle.Proof.DcVa
