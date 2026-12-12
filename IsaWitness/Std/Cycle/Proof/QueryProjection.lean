/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts

/-! # D381/A40 QueryProjection: projected registers across pure queries and failed checks

The obligations of `prog_runOK_projQuiet` for calls that change no register, memory or tags. They cover:
- a call ending normally (`runOK2P_of_same`), in particular every `Call.query` whose precondition holds
  (`query_runOK2P`);
- a call raising an allowed exception that is not taken, such as a failed SEE or UNDEFINED check
  (`runOK2P_of_untaken`);
- a call raising a taken exception, for any end condition `E` that holds there (`runOK2P_of_taken`).

In each case the projection at the result state is the start projection (`projRegs_of_same`). -/

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- `ExecInvP` is kept by a step changing no register, memory or tags. -/
theorem execInvP_same {W : Footprint} {sX s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (ht : t.tags = s.tags) (h : ExecInvP W sX s) : ExecInvP W sX t :=
  ⟨execInvW_same hr hm ht h.1, by rw [hr]; exact h.2⟩

/-- The start projection is kept by a step changing no register. -/
theorem projRegs_of_same {W : Footprint} {sX s t : State} (hr : t.regs = s.regs) (h : ExecInvP W sX s) :
    projRegs t = projRegs sX := by
  rw [show projRegs t = projRegs s by unfold projRegs; rw [hr]]
  exact projRegs_of_execInvP h

/-- **Normal end, nothing changed.** -/
theorem runOK2P_of_same {α : Type} {E : State → Prop} {W : Footprint} {sX s t : State} {x : SailM α} {v : α}
    (hs : ExecInvP W sX s) (h : x s = .ok v t) (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) :
    RunOK2 (ExecInvP W sX) (ExecW sX) E (x s) := by
  rw [h]
  exact (runOK2_ok v t).2 (execInvP_same hr hm ht hs)

/-- **Pure queries.** -/
theorem query_runOK2P {β : Type} {E : State → Prop} {W : Footprint} {sX u : State}
    (hs : ExecInvP W sX u) (q : RegQuery β) (hpre : q.pre u.regs) :
    RunOK2 (ExecInvP W sX) (ExecW sX) E ((Call.query q).run u) := by
  obtain ⟨v, t, hrun, hr, hm, ht, _⟩ := q.declared.1 u hpre
  exact runOK2P_of_same hs (by simpa only [Call.run] using hrun) hr hm ht

/-- **Failed checks: an allowed exception that is not taken**, nothing changed. -/
theorem runOK2P_of_untaken {α : Type} {E : State → Prop} {W : Footprint} {sX s t : State} {x : SailM α}
    {e : exception} (hs : ExecInvP W sX s) (h : x s = .error (.User e) t) (ha : AllowedExc e)
    (hn : IsExceptionTaken e = false) (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) :
    RunOK2 (ExecInvP W sX) (ExecW sX) E (x s) := by
  rw [h]
  refine (runOK2_user e t).2 ⟨ha, ?_⟩
  rw [hn]
  exact execW_same hr hm ht (execInv_iff.1 (execInvW_iff.1 hs.1).1).1

/-- **A taken exception** whose result state satisfies the end condition. -/
theorem runOK2P_of_taken {α : Type} {E : State → Prop} {W : Footprint} {sX s t : State} {x : SailM α}
    {e : exception} (h : x s = .error (.User e) t) (hk : IsExceptionTaken e = true) (hE : E t) :
    RunOK2 (ExecInvP W sX) (ExecW sX) E (x s) := by
  rw [h]
  refine (runOK2_user e t).2 ⟨?_, ?_⟩
  · unfold AllowedExc; rw [hk]; simp
  · rw [hk]; exact hE

end

end IsaWitness.Std.Cycle.Proof
