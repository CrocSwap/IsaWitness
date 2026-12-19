/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroPhysV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.CycleSysFrames.F03

/-! # D369/A26/D1046: cache descriptor construction is quiet in V3 (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak

namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem bind_ok_elim' {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

/-- **Cache descriptor construction, V3 quiet** (any access type and cache record, success path). -/
theorem cacheDesc_quiet (k : AccessType) (cr : CacheRecord) (s t : State) (acc : AccessDescriptor)
    (h : (NewAccDesc k >>= fun a => pure { a with
      cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope }) s = .ok acc t) :
    t.events = s.events ∧ EventsPrefixZva s t ∧ eventDelta s t = [] ∧
      dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t := by
  obtain ⟨a, u, hn, hp⟩ := bind_ok_elim' h
  have hu : u.events = s.events := congrArg (fun p => p.2.2.1) (sysFrame_newAccDesc k s a u hn)
  have ht : t = u := by
    simp only [Pure.pure, EStateM.pure] at hp
    cases hp; rfl
  subst ht
  have hd : eventDelta s t = [] := by simp [eventDelta, hu]
  refine ⟨hu, EventsPrefixZva.of_eq hu, hd, ?_, ?_⟩
  · rw [hd]; rfl
  · intro e he; rw [hd] at he; cases he

end IsaWitness.Std.Cycle.Proof.DcVa
