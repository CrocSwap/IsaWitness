/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySError
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

source_no_user entrySyncPlan_noUser : fun (el : BitVec 2) => entrySyncPlan el
source_projection_frame entrySyncPlan_rmte : fun (el : BitVec 2) => entrySyncPlan el using rmte

/-- The entry prefix reaches the model tail with the same registers. The synchronization
flag records whether the check still has to run after entry. -/
public theorem takeException_tail (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off :
    Int)
    (s t : State) (hc : EntryCtx el s) (e : exception)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ (sync : Bool) (s2 : State), s2.regs = s.regs ∧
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
  obtain ⟨s1, h32, h1r, _, _, _⟩ := hc.targetA64
  have htx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0 := by
    rcases hc.noTx with hf | hd
    · exact Or.inl (query_feat _ _ _ hf)
    · exact Or.inr hd
  rw [takeException_runs_plan el rec ret off s s1 hEL h32 h1r hc.notBelow hH] at h
  obtain ⟨⟨before, sync⟩, u, hp, h⟩ := bind_user h (entrySyncPlan_noUser el s1)
  have planFrame := entrySyncPlan_rmte el s1
  rw [hp] at planFrame
  have hur : u.regs = s.regs := (congrArg Prod.fst planFrame).trans h1r
  have finish (b : Bool) (v : State) (hv : v.regs = s.regs)
      (hr : afterSync el rec ret off b v = .error (.User e) t) :
      ∃ (sync : Bool) (s2 : State), s2.regs = s.regs ∧
        takeTail el rec ret off sync s2 = .error (.User e) t := by
    rw [afterSync_quiet el rec ret off b v (hv ▸ htx)] at hr
    exact ⟨b, v, hv, hr⟩
  cases before
  · exact finish sync u hur h
  · have huA64 : u.regs.PSTATE.nRW = 0#1 := hur ▸ hc.fromA64
    have hs := serror_preserves_of_a64 false u huA64
    change ((TakeUnmaskedPhysicalSErrorInterrupts false >>= fun _ => afterSync el rec ret off false)
        u) = _ at h
    obtain ⟨_, v, hsRun, h⟩ := bind_user h hs.1
    have hsFrame := hs.2
    rw [hsRun] at hsFrame
    exact finish false v ((congrArg Prod.fst hsFrame).trans hur) h

end IsaWitness.Std.Exception.Iesb
