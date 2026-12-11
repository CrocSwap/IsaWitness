module
public import IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
import all IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
public import IsaWitness.Std.Forms.ScalarFP.Execution
public import IsaWitness.Std.Arch.LoadStore.Pair.Defs
public import IsaWitness.Std.Kit.LoadStore.Writeback.Defs
import all IsaWitness.Std.Forms.ScalarFP.Execution.Defs
public meta import Lean

open Lean Elab Tactic Meta
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
namespace IsaWitness.Std.Cycle.Proof.S3SeeRaisesFp
set_option autoImplicit false

/-!
# Shared FP summary lemmas for the heavy forms (decision 144)

The census tactic re-walks the same FP execution wrappers (`finish` → `writeV` → `storeWith` / `lengthSetup` /
`askEnabled`, then `accumulate`, `calculation`) in every split branch of every FP form. Here each wrapper is proven
once, and `fp_rk_cases` applies these lemmas by head before the generic step.
-/

public section

/-- Writing an FP result raises only SEE-free kinds. -/
theorem rk_finish (fmt : Forms.ScalarFP.Format) (dst : Fin 32) (seed : BitVec 128) (value : BitVec fmt.bits) :
    (Forms.ScalarFP.finish fmt dst seed value).Raises seeFreeKinds := by
  unfold Forms.ScalarFP.finish
  repeat' (first | assumption | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

/-- FP accumulation with SEE-free arithmetic. -/
theorem rk_accumulate (fmt : Forms.ScalarFP.Format) (dst : Fin 32) (fpcr : BitVec 64) (mergeSource : Fin 32)
    (arithmetic : BitVec 64 → Forms.ScalarFP.Effects (BitVec fmt.bits)) (h : ∀ c, EffRF (arithmetic c)) :
    (Forms.ScalarFP.accumulate fmt dst fpcr mergeSource arithmetic).Raises seeFreeKinds := by
  unfold Forms.ScalarFP.accumulate
  repeat' (first | assumption | (apply rk_lower _ _ (h _) (fun a => rk_finish _ _ _ a)) | srk_kont | srk_kind | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

/-- FP calculation with SEE-free arithmetic. -/
theorem rk_calculation {α : Type} (fmt : Forms.ScalarFP.Format) (dst mergeSource : Fin 32) (operands : Regs → α)
    (arithmetic : α → BitVec 64 → Forms.ScalarFP.Effects (BitVec fmt.bits)) (h : ∀ a c, EffRF (arithmetic a c)) :
    (Forms.ScalarFP.calculation fmt dst mergeSource operands arithmetic).Raises seeFreeKinds := by
  unfold Forms.ScalarFP.calculation
  repeat' (first | assumption | (apply rk_accumulate _ _ _ _ _ (h _)) | srk_kont | srk_kind | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

/-- The SPE tail of a load/store. -/
theorem rk_speTail : LdstKit.speTail.Raises seeFreeKinds := by
  unfold LdstKit.speTail
  repeat' (first | assumption | srk_kont | srk_kind | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

/-- Writeback, then the SPE tail. -/
theorem rk_wbTail (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64) : (LdstKit.wbTail Rn wb wbU a).Raises seeFreeKinds := by
  unfold LdstKit.wbTail LdstKit.setBase LdstKit.setSP LdstKit.setX
  repeat' (first | exact rk_speTail | assumption | srk_kont | srk_kind | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

/-- Pair register writes. -/
theorem rk_setPair (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5) (d1 d2 : BitVec dsz) {k : Prog}
    (h : k.Raises seeFreeKinds) : (LdstKit.setPair dsz signed rtU Rt Rt2 d1 d2 k).Raises seeFreeKinds := by
  unfold LdstKit.setPair LdstKit.setX
  repeat' (first | exact h | assumption | srk_kont | srk_kind | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

end

private meta def fpRule : Name → Option Name
  | ``Forms.ScalarFP.finish => some ``rk_finish
  | ``Forms.ScalarFP.accumulate => some ``rk_accumulate
  | ``Forms.ScalarFP.calculation => some ``rk_calculation
  | ``LdstKit.speTail => some ``rk_speTail
  | ``LdstKit.wbTail => some ``rk_wbTail
  | ``LdstKit.setPair => some ``rk_setPair
  | _ => none

/-- Apply a shared FP summary lemma when the program head is an FP execution wrapper. -/
elab "fp_wrap" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.getAppFn.isConstOf ``Prog.Raises do throwError "fp_wrap: not a raise-kind goal"
  let p := t.getAppArgs.back!.consumeMData.headBeta
  let some h := p.getAppFn.constName? | throwError "fp_wrap: no constant head"
  let some rule := fpRule h | throwError "fp_wrap: no rule for {h}"
  let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p))
  replaceMainGoal (← g'.apply (← mkConstWithFreshMVarLevels rule))

/-- The census loop with the shared FP summaries tried first. -/
macro "fp_rk_cases" : tactic =>
  `(tactic| (
    intro c hc
    intros
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | assumption | fp_wrap | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)))

end IsaWitness.Std.Cycle.Proof.S3SeeRaisesFp
