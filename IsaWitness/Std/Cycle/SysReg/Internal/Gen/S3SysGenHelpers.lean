/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import IsaWitness.Std.Model.EndOfDecode

/-!
# S3: system-register generator helpers (`SysGen.okS.*`)

Call-site lemmas for helpers that the system-register generator's per-register roots call: `EDSCR_read`,
`Halted` and `AArch64_GetNumEventCountersAccessible`. Each keeps the strong mode. The event-counter count is read from
`NUM_PMU_COUNTERS`, which the user context bounds to `[0, 31]`, so the `ConstrainUnpredictableInteger 0 total`
assertion holds.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

private theorem ps_chooseAt' {W : Footprint} {sX : IsaWitness.Std.State} (q : Sail.Primitive) (l : ChoiceLabel) :
    Ps W sX (PreSail.chooseAt q l : SailM q.reflect) :=
  ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

private theorem ps_pick {W : Footprint} {sX : IsaWitness.Std.State} {α : Type} (l : ChoiceLabel) (a : α)
    (xs : List α) : Ps W sX (internal_pick_at l (a :: xs) : SailM α) :=
  ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

private theorem ps_range {W : Footprint} {sX : IsaWitness.Std.State} (l : ChoiceLabel) (lo hi : Int) (h : lo ≤ hi) :
    Ps W sX (ArmFull.undefined_range_at l lo hi : SailM Int) := by
  unfold ArmFull.undefined_range_at PreSail.undefined_range_at
  simp only [h, ↓reduceIte]
  exact ps_bind (ps_chooseAt' _ _) fun _ => ps_pure _

/-- A first step whose result is a function of the registers, with a property the strong mode guarantees. -/
private theorem ps_bind_run {W : Footprint} {sX : IsaWitness.Std.State} {α β : Type} {a : SailM α}
    {k : α → SailM β} (f : Regs → α) (P : α → Prop) (hrun : ∀ s, a s = .ok (f s.regs) s)
    (hP : ∀ s, ExecInvW W sX s → P (f s.regs)) (hk : ∀ v, P v → Ps W sX (k v)) : Ps W sX (a >>= k) :=
  fun s hs => by
    have h : (a >>= k) s = k (f s.regs) s := by simp only [bind, EStateM.bind, hrun]
    rw [h]; exact hk _ (hP s hs) s hs

local macro "ps_step" : tactic => `(tactic| first
  | exact ps_pure _ | exact ps_readReg _ | exact ps_occLabel _ | exact ps_chooseAt' _ _ | exact ps_pick _ _ _
  | exact ps_el2Enabled _ _ | exact ps_isFeatureImplemented _ _ _ | exact ps_haveEL _ _ _
  | exact ps_assert _ _ (by assumption) | exact ps_assert _ _ (decide_eq_true (by assumption))
  | exact ps_range _ _ _ (by omega)
  | rw [map_eq_pure_bind]
  | refine ps_bind ?_ fun _ => ?_
  | refine ps_ite _ ?_ ?_
  | (intro _ _))

/-- `ConstrainUnpredictableInteger low high` keeps the strong mode when `low ≤ high` (its assertion). -/
theorem constrainUnpredictableInteger_ps {W : Footprint} {sX : IsaWitness.Std.State} (low high : Int)
    (which : Unpredictable) (h : low ≤ high) : Ps W sX (ConstrainUnpredictableInteger low high which) := by
  unfold ConstrainUnpredictableInteger undefined_Constraint undefined_bool_at
  iterate 40 (all_goals (try ps_step))

/-- `EDSCR_read` only reads registers. -/
theorem edscrRead_ps {W : Footprint} {sX : IsaWitness.Std.State} : Ps W sX (EDSCR_read ()) := by
  unfold EDSCR_read
  exact ps_bind (ps_readReg _) fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _

/-- `Halted` only reads registers. -/
theorem halted_ps {W : Footprint} {sX : IsaWitness.Std.State} : Ps W sX (Halted ()) :=
  ps_of_same fun s => ⟨_, _, halted_run s, rfl, rfl, rfl⟩

private theorem getNumEventCounters_run (s : IsaWitness.Std.State) :
    GetNumEventCounters () s = .ok (Register.NUM_PMU_COUNTERS.get s.regs) s := by
  unfold GetNumEventCounters __IMPDEF_integer ImpDefInt
  simp (config := {decide := true}) only [↓reduceIte]
  rfl

/-- `AArch64_GetNumEventCountersAccessible` keeps the strong mode: the implemented count is at least 0. -/
theorem getNumEventCountersAccessible_ps {W : Footprint} {sX : IsaWitness.Std.State} :
    Ps W sX (AArch64_GetNumEventCountersAccessible ()) := by
  unfold AArch64_GetNumEventCountersAccessible undefined_int_at HaveFeatHPMN0
  refine ps_bind (ps_bind (ps_occLabel _) fun _ => ps_chooseAt' _ _) fun _ => ?_
  refine ps_bind_run (fun r => Register.NUM_PMU_COUNTERS.get r) (fun v => 0 ≤ v) getNumEventCounters_run
    (fun s hs => ((cycleExecReady_iff s).1 hs.1.1.1).1.user.pmuCounters.1) fun total ht => ?_
  iterate 40 (all_goals (try (first | exact constrainUnpredictableInteger_ps _ _ _ ht | ps_step)))

/-! ## Call-site forms for the system-register generator (`SysGen.okS.<model constant>`): leading `WriteFpOK W` and
`nRW = 0` hypotheses, then the model arguments, then the premises. -/

theorem SysGen.okS.ArmFull.Functions.EDSCR_read {W : Footprint} {sX : IsaWitness.Std.State}
    (_hFp : WriteFpOK W) (_ha64 : sX.regs.PSTATE.nRW = 0#1) (u : Unit) : Ps W sX (EDSCR_read u) :=
  edscrRead_ps

theorem SysGen.okS.ArmFull.Functions.Halted {W : Footprint} {sX : IsaWitness.Std.State}
    (_hFp : WriteFpOK W) (_ha64 : sX.regs.PSTATE.nRW = 0#1) (u : Unit) : Ps W sX (Halted u) :=
  halted_ps

theorem SysGen.okS.ArmFull.Functions.AArch64_GetNumEventCountersAccessible {W : Footprint}
    {sX : IsaWitness.Std.State} (_hFp : WriteFpOK W) (_ha64 : sX.regs.PSTATE.nRW = 0#1) (u : Unit) :
    Ps W sX (AArch64_GetNumEventCountersAccessible u) :=
  getNumEventCountersAccessible_ps

theorem SysGen.okS.ArmFull.Functions.ConstrainUnpredictableInteger {W : Footprint} {sX : IsaWitness.Std.State}
    (_hFp : WriteFpOK W) (_ha64 : sX.regs.PSTATE.nRW = 0#1) (low high : Int) (which : Unpredictable)
    (h : low ≤ high) : Ps W sX (ConstrainUnpredictableInteger low high which) :=
  constrainUnpredictableInteger_ps low high which h

/-- Satisfiability witness for the full hypothesis sets of the four lemmas above (the pilot state, `W = [SEE]`,
`low = high = 0`), with each call's run from that state. -/
theorem s3_sysGenHelpers_sat :
    ∃ (W : Footprint) (sX : IsaWitness.Std.State) (low high : Int),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ low ≤ high ∧ ExecInvW W sX sX ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (EDSCR_read () sX) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Halted () sX) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_GetNumEventCountersAccessible () sX) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
        (ConstrainUnpredictableInteger low high Unpredictable.Unpredictable_PMUEVENTCOUNTER sX) := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  have hExec : ExecInv (witState witMemMapped) (witState witMemMapped) :=
    execInv_start _ ((cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩)
      ⟨witRegs_syncCfg, thisInstrA64_iff.2 rfl⟩ witRegs_kernelCfg rfl
  have ha64 : (witState witMemMapped).regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  have hW : WriteFpOK [.bInt .SEE] := writeFpOK_of_strict fun el hel => by
    unfold Exception.Disj
    change (Exception.entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
      (Exception.Iesb.entrySub.spe ++ [.bInt .SEE]))).Pairwise _ ∧ _
    rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hStart : ExecInvW [.bInt .SEE] (witState witMemMapped) (witState witMemMapped) :=
    ⟨hExec, Exception.restore_self [.bInt .SEE] _⟩
  have hle : (0 : Int) ≤ 0 := Int.le_refl 0
  refine ⟨_, _, 0, 0, hW, ha64, hle, hStart, ?_, ?_, ?_, ?_⟩
  · exact edscrRead_ps _ hStart
  · exact halted_ps _ hStart
  · exact getNumEventCountersAccessible_ps _ hStart
  · exact constrainUnpredictableInteger_ps 0 0 _ hle _ hStart

#print axioms constrainUnpredictableInteger_ps
#print axioms edscrRead_ps
#print axioms halted_ps
#print axioms getNumEventCountersAccessible_ps
#print axioms s3_sysGenHelpers_sat
#print axioms SysGen.okS.ArmFull.Functions.EDSCR_read
#print axioms SysGen.okS.ArmFull.Functions.Halted
#print axioms SysGen.okS.ArmFull.Functions.AArch64_GetNumEventCountersAccessible
#print axioms SysGen.okS.ArmFull.Functions.ConstrainUnpredictableInteger

end

end IsaWitness.Std.Cycle.Proof
