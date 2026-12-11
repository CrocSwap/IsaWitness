module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime

/-!
`PMUCounterMask` keeps the strong mode (seed for the `AArch64_SysRegWrite` prefix, decision 146). Its asserts
`0 ≤ n ≤ 64` hold because `n` is `MDCR_EL2.HPMN` (5 bits), the implemented count (`PmuCountersWellFormed`: ≤ 31, a
`CycleExecReady` field), or a constrained choice in `[0, count)`. No new premise.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

public section

private theorem numPmu_bound {W : Footprint} {sX s : IsaWitness.Std.State} (hs : ExecInvW W sX s) :
    0 ≤ Register.NUM_PMU_COUNTERS.get s.regs ∧ Register.NUM_PMU_COUNTERS.get s.regs ≤ 31 :=
  ((cycleExecReady_iff s).1 hs.1.1.1).1.user.pmuCounters

local macro "pm_step" : tactic => `(tactic| first
  | exact ps_pure _ | exact ps_readReg _ | exact ps_occLabel _ | exact ps_chooseAt' _ _ | exact ps_pick _ _ _
  | exact ps_el2Enabled _ _ | exact ps_isFeatureImplemented _ _ _ | exact ps_haveEL _ _ _
  | exact ps_assert _ _ (by assumption)
  | exact ps_assert _ _ (decide_eq_true (by assumption))
  | exact ps_assert _ _ (by simp only [decide_eq_true_eq, ge_iff_le]; omega)
  | exact ps_assert _ _ (by simp only [Sail.Int.toNatChecked, decide_eq_true_eq, ge_iff_le] at *; omega)
  | rw [map_eq_pure_bind]
  | (refine ps_bind_run (fun r => Register.NUM_PMU_COUNTERS.get r) (fun v => 0 ≤ v ∧ v ≤ 31) getNumEventCounters_run
      (fun s hs => numPmu_bound hs) fun total ht => ?_)
  | refine ps_bind ?_ fun _ => ?_
  | refine ps_ite _ ?_ ?_
  | (intro _ _))

/-- A first step with a known value and no state change at every strong state. -/
private theorem ps_bind_runI {W : Footprint} {sX : IsaWitness.Std.State} {α β : Type} {a : SailM α}
    {k : α → SailM β} (v : α) (hrun : ∀ s, ExecInvW W sX s → a s = .ok v s) (hk : Ps W sX (k v)) :
    Ps W sX (a >>= k) := fun s hs => by
  have h : (a >>= k) s = k v s := by simp only [bind, EStateM.bind, hrun s hs]
  rw [h]; exact hk s hs

private theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (a b : SailM α) (k : α → SailM β) :
    ((if c then a else b) >>= k) = if c then a >>= k else b >>= k := by
  split <;> rfl

/-- `AArch64_GetNumEventCountersAccessible` hands its continuation a count in `[0, 31]`. -/
theorem ps_bind_numAccessible {W : Footprint} {sX : IsaWitness.Std.State} {β : Type} {k : Int → SailM β}
    (hk : ∀ n, 0 ≤ n → n ≤ 31 → Ps W sX (k n)) :
    Ps W sX (AArch64_GetNumEventCountersAccessible () >>= k) := by
  unfold AArch64_GetNumEventCountersAccessible undefined_int_at HaveFeatHPMN0 ConstrainUnpredictableInteger
    undefined_Constraint undefined_bool_at
  simp only [bind_assoc, pure_bind]
  iterate 60 (all_goals (try (first
    | exact hk _ (by omega) (by omega)
    | (rw [ite_bind']; simp only [bind_assoc, pure_bind])
    | (simp only [bind_assoc, pure_bind]; done)
    | (simp only [bind_assoc])
    | (simp only [pure_bind])
    | (rw [ArmFull.undefined_range_at, PreSail.undefined_range_at]; simp only [*, ↓reduceIte, bind_assoc, pure_bind])
    | pm_step)))
  done

/-- `PMUCounterMask` keeps the strong mode. -/
theorem pmuCounterMask_ps {W : Footprint} {sX : IsaWitness.Std.State} : Ps W sX (PMUCounterMask ()) := by
  unfold PMUCounterMask undefined_int_at
  refine ps_bind (ps_bind (ps_occLabel _) fun _ => ps_chooseAt' _ _) fun _ => ?_
  refine ps_bind_runI false (fun s hs => SysGen.cUsingAArch32 (execW_of_execInv hs.1)) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
  refine ps_bind_numAccessible fun n h0 h1 => ?_
  iterate 30 (all_goals (try pm_step))
  done

theorem SysGen.okS.ArmFull.Functions.PMUCounterMask {W : Footprint} {sX : IsaWitness.Std.State}
    (_hFp : WriteFpOK W) (_ha64 : sX.regs.PSTATE.nRW = 0#1) (u : Unit) : Ps W sX (PMUCounterMask u) :=
  pmuCounterMask_ps

end

end IsaWitness.Std.Cycle.Proof
