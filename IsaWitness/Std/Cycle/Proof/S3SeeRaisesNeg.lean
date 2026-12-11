module
public import IsaWitness.Std.Cycle.Proof.S3SeeRaisesKern
import all IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
public import IsaWitness.Std.Forms.ScalarFP.NegatedArithmeticValue
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpArithmeticRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpMulDivRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpUnpackRaises
public meta import Lean

open Lean Elab Tactic Meta
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore IsaWitness.Std.Cycle.Proof.S3SeeRaisesFp IsaWitness.Std.Cycle.Proof.S3SeeRaisesKern
namespace IsaWitness.Std.Cycle.Proof.S3SeeRaisesNeg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-!
# Fused / negated FP multiply kernels raise only SEE-free kinds (cleanup 2.3)

`Fmsub`, `Fnmadd`, `Fnmsub` (and `Fnmul`) run `fpMulAdd` (`fpMul`) between optional sign flips (`Sign.value`).
Each kernel is the DecodeEL0 safety lemma (`fpMulAdd_safe`, `fpMul_safe`, `sign_safe`), lowered by `rk_lower`.
-/

public section

section
variable {real : Type} [SailReal real] [SailReal.Laws real]
open Forms.ScalarFP

theorem rk_negateProg (fmt : Forms.ScalarFP.Format) (enabled : Bool) (operand : BitVec fmt.bits)
    {next : BitVec fmt.bits → Prog} (h : ∀ v, (next v).Raises seeFreeKinds) :
    (NegatedArithmetic.negateProg (real := real) fmt enabled operand next).Raises seeFreeKinds := by
  unfold NegatedArithmetic.negateProg
  split
  · exact .peek fun ctrl => rk_lower _ _ (effRF_of_safe _ (Decode.ScalarFpSafety.sign_safe _ _ _ _ _)) h
  · exact h _

theorem rk_fusedProgCore (fmt : Forms.ScalarFP.Format) (negN negA : Bool) (d : Fin 32) (a n m : BitVec fmt.bits)
    (fpcr : BitVec 64) (seed : BitVec 128) :
    (NegatedArithmetic.fusedProgCore (real := real) fmt negN negA d a n m fpcr seed).Raises seeFreeKinds := by
  unfold NegatedArithmetic.fusedProgCore
  exact rk_negateProg _ _ _ fun a => rk_negateProg _ _ _ fun n =>
    rk_lower _ _ (effRF_of_safe _ (Decode.ScalarFpSafety.fpMulAdd_safe _ _ _ _ _ _)) (fun v => rk_finish _ _ _ v)

theorem rk_mulProgCore (fmt : Forms.ScalarFP.Format) (d : Fin 32) (n m : BitVec fmt.bits) (fpcr : BitVec 64)
    (seed : BitVec 128) :
    (NegatedArithmetic.mulProgCore (real := real) fmt d n m fpcr seed).Raises seeFreeKinds := by
  unfold NegatedArithmetic.mulProgCore
  exact rk_lower _ _ (effRF_of_safe _ (Decode.ScalarFpSafety.fpMul_safe _ _ _ _))
    (fun out => rk_negateProg _ _ _ fun v => rk_finish _ _ _ v)

theorem rk_bodyProg {α : Type} (src : Fin 32) (operands : Regs → α) {core : α → BitVec 64 → BitVec 128 → Prog}
    (h : ∀ a c s, (core a c s).Raises seeFreeKinds) :
    (NegatedArithmetic.bodyProg src operands core).Raises seeFreeKinds := by
  unfold NegatedArithmetic.bodyProg
  repeat' (first | exact h _ _ _ | assumption | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)

theorem rk_fusedProgram (fmt : Forms.ScalarFP.Format) (negN negA : Bool) (d n m a : Fin 32) :
    (NegatedArithmetic.fusedProgram (real := real) fmt negN negA d n m a).Raises seeFreeKinds := by
  unfold NegatedArithmetic.fusedProgram
  exact rk_bodyProg _ _ fun _ _ _ => rk_fusedProgCore _ _ _ _ _ _ _ _ _

theorem rk_mulProgram (fmt : Forms.ScalarFP.Format) (d n m : Fin 32) :
    (NegatedArithmetic.mulProgram (real := real) fmt d n m).Raises seeFreeKinds := by
  unfold NegatedArithmetic.mulProgram
  exact rk_bodyProg _ _ fun _ _ _ => rk_mulProgCore _ _ _ _ _ _

end
end

private meta def negRule : Name → Option Name
  | ``Forms.ScalarFP.NegatedArithmetic.fusedProgram => some ``rk_fusedProgram
  | ``Forms.ScalarFP.NegatedArithmetic.mulProgram => some ``rk_mulProgram
  | ``Forms.ScalarFP.NegatedArithmetic.fusedProgCore => some ``rk_fusedProgCore
  | ``Forms.ScalarFP.NegatedArithmetic.mulProgCore => some ``rk_mulProgCore
  | _ => none

/-- Close a raise-kind goal whose program head is a fused / negated multiply program. -/
elab "neg_wrap" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.getAppFn.isConstOf ``Prog.Raises do throwError "neg_wrap: not a raise-kind goal"
  let p := t.getAppArgs.back!.consumeMData.headBeta
  let some h := p.getAppFn.constName? | throwError "neg_wrap: no constant head"
  let some rule := negRule h | throwError "neg_wrap: no rule for {h}"
  let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p))
  replaceMainGoal (← g'.apply (← mkConstWithFreshMVarLevels rule))

/-- The census loop with the fused-multiply, kernel and FP-wrapper summaries tried first. -/
macro "neg_rk_cases" : tactic =>
  `(tactic| (
    intro c hc
    intros
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | assumption | neg_wrap | kern_wrap | fp_wrap | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)))

end IsaWitness.Std.Cycle.Proof.S3SeeRaisesNeg
