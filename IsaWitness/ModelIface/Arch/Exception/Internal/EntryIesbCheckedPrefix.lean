/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbPrefix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbPrefix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySError
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
public import IsaWitness.ModelIface.Core.Tools.NoUser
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

/-- The actual entry prefix reaches the model tail with the same registers once
the model's entry assertion has passed. The remaining controls exclude the
separate halted and transactional branches. -/
public theorem takeException_tail_of_checks (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (s s1 t : State)
    (hEL : haveELB s.regs el = true) (h32 : ELUsingAArch32 el s = .ok false s1)
    (h1r : s1.regs = s.regs) (notBelow : s.regs.PSTATE.EL.toNat ≤ el.toNat)
    (running : haltedB s.regs = false) (a64 : s.regs.PSTATE.nRW = 0#1)
    (htx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0)
    (e : exception) (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ (sync : Bool) (s2 : State), s2.regs = s.regs ∧
      takeTail el rec ret off sync s2 = .error (.User e) t := by
  rw [takeException_runs_plan el rec ret off s s1 hEL h32 h1r notBelow running] at h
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
  · have huA64 : u.regs.PSTATE.nRW = 0#1 := hur ▸ a64
    have hs := serror_preserves_of_a64 false u huA64
    change ((TakeUnmaskedPhysicalSErrorInterrupts false >>= fun _ => afterSync el rec ret off false)
        u) = _ at h
    obtain ⟨_, v, hsRun, h⟩ := bind_user h hs.1
    have hsFrame := hs.2
    rw [hsRun] at hsFrame
    exact finish false v ((congrArg Prod.fst hsFrame).trans hur) h

end IsaWitness.Std.Exception.Iesb
