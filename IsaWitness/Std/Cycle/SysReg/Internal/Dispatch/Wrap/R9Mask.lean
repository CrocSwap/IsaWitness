module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

public section

private theorem pw_pick {W : Footprint} {sX : IsaWitness.Std.State} {α : Type} (l : ChoiceLabel) (a : α)
    (xs : List α) : Pw W sX (internal_pick_at l (a :: xs) : SailM α) :=
  pw_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem pw_bind_run {W : Footprint} {sX : IsaWitness.Std.State} {α β : Type} {a : SailM α}
    {k : α → SailM β} (f : Regs → α) (P : α → Prop) (hrun : ∀ s, a s = .ok (f s.regs) s)
    (hP : ∀ s, ExecW sX s → P (f s.regs)) (hk : ∀ v, P v → Pw W sX (k v)) : Pw W sX (a >>= k) :=
  fun s hs => by
    have h : (a >>= k) s = k (f s.regs) s := by simp only [bind, EStateM.bind, hrun]
    rw [h]; exact hk _ (hP s hs) s hs
private theorem getNumEventCounters_run (s : IsaWitness.Std.State) :
    GetNumEventCounters () s = .ok (Register.NUM_PMU_COUNTERS.get s.regs) s := by
  unfold GetNumEventCounters __IMPDEF_integer ImpDefInt
  simp (config := {decide := true}) only [↓reduceIte]
  rfl
private theorem pw_haveEL' {W : Footprint} {sX : IsaWitness.Std.State} (el : BitVec 2) : Pw W sX (HaveEL el) :=
  pw_of_same fun s => ⟨_, _, Regime.haveEL_run el s, rfl, rfl, rfl⟩
private theorem numPmu_bound {sX s : IsaWitness.Std.State} (hs : ExecW sX s) :
    0 ≤ Register.NUM_PMU_COUNTERS.get s.regs ∧ Register.NUM_PMU_COUNTERS.get s.regs ≤ 31 :=
  ((cycleExecReady_iff s).1 hs.1).1.user.pmuCounters

local macro "pmw_step" : tactic => `(tactic| first
  | exact pw_pure _ | exact pw_readReg _ | exact pw_occLabel _ | exact pw_chooseAt _ _ | exact pw_pick _ _ _
  | exact pw_el2Enabled _ _ | exact pw_isFeatureImplemented _ _ _ | exact pw_haveEL' _
  | exact pw_assert _ _ (by assumption)
  | exact pw_assert _ _ (decide_eq_true (by assumption))
  | exact pw_assert _ _ (by simp only [decide_eq_true_eq, ge_iff_le]; omega)
  | exact pw_assert _ _ (by simp only [Sail.Int.toNatChecked, decide_eq_true_eq, ge_iff_le] at *; omega)
  | rw [map_eq_pure_bind]
  | (refine pw_bind_run (fun r => Register.NUM_PMU_COUNTERS.get r) (fun v => 0 ≤ v ∧ v ≤ 31) getNumEventCounters_run
      (fun s hs => numPmu_bound hs) fun total ht => ?_)
  | refine pw_bind ?_ fun _ => ?_
  | refine pw_ite _ ?_ ?_
  | (intro _ _))

/-- A first step with a known value and no state change at every strong state. -/
private theorem pw_bind_runI {W : Footprint} {sX : IsaWitness.Std.State} {α β : Type} {a : SailM α}
    {k : α → SailM β} (v : α) (hrun : ∀ s, ExecW sX s → a s = .ok v s) (hk : Pw W sX (k v)) :
    Pw W sX (a >>= k) := fun s hs => by
  have h : (a >>= k) s = k v s := by simp only [bind, EStateM.bind, hrun s hs]
  rw [h]; exact hk s hs

private theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (a b : SailM α) (k : α → SailM β) :
    ((if c then a else b) >>= k) = if c then a >>= k else b >>= k := by
  split <;> rfl

/-- `AArch64_GetNumEventCountersAccessible` hands its continuation a count in `[0, 31]`. -/
theorem pw_bind_numAccessible {W : Footprint} {sX : IsaWitness.Std.State} {β : Type} {k : Int → SailM β}
    (hk : ∀ n, 0 ≤ n → n ≤ 31 → Pw W sX (k n)) :
    Pw W sX (AArch64_GetNumEventCountersAccessible () >>= k) := by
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
    | pmw_step)))
  done

/-- `PMUCounterMask` keeps the weak mode. -/
theorem pmuCounterMask_pw {W : Footprint} {sX : IsaWitness.Std.State} : Pw W sX (PMUCounterMask ()) := by
  unfold PMUCounterMask undefined_int_at
  refine pw_bind (pw_bind (pw_occLabel _) fun _ => pw_chooseAt _ _) fun _ => ?_
  refine pw_bind_runI false (fun s hs => SysGen.cUsingAArch32 hs) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
  refine pw_bind_numAccessible fun n h0 h1 => ?_
  iterate 30 (all_goals (try pmw_step))
  done

theorem accessible_pw {W : Footprint} {sX : State} : Pw W sX (AArch64_GetNumEventCountersAccessible ()) := by
  simpa only [bind_pure] using (pw_bind_numAccessible (W := W) (sX := sX) (k := pure) (fun _ _ _ => pw_pure _))
end
end IsaWitness.Std.Cycle.Proof
