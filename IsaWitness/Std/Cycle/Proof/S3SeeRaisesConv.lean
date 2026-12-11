module
public import IsaWitness.Std.Cycle.Proof.S3SeeRaisesNeg
import all IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
public import IsaWitness.Std.Forms.ScalarFP.ConvertValue
public import IsaWitness.Std.Forms.ScalarFP.ToIntValue
public meta import Lean

open Lean Elab Tactic Meta
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore IsaWitness.Std.Cycle.Proof.S3SeeRaisesFp
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesKern IsaWitness.Std.Cycle.Proof.S3SeeRaisesNeg
namespace IsaWitness.Std.Cycle.Proof.S3SeeRaisesConv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-!
# Scalar integer/FP conversions raise only SEE-free kinds (cleanup 2.3)

`Scvtf`/`Ucvtf` (general register to FP, scaled or not) run `Convert.transfer` = `integerToFloatAt` lowered onto
`writeback`. `Fcvtzs`/`Fcvtzu` (FP to general register) run `ToInt.transfer` = `convertAt` (`floatToIntegerScaled` at
word or doubleword) lowered onto `writeback`. Each kernel is its DecodeEL0 safety lemma, lowered by `rk_lower`.
-/

local macro "rk_gen" : tactic =>
  `(tactic| repeat' (first | assumption | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta))

public section

section
variable {real : Type} [SailReal real] [SailReal.Laws real]

theorem rk_convWriteback (fmt : Forms.ScalarFP.Format) (d : Fin 32) (merge : Bool) (seed : BitVec 128)
    (value : BitVec fmt.bits) : (Forms.ScalarFP.Convert.writeback fmt d merge seed value).Raises seeFreeKinds := by
  unfold Forms.ScalarFP.Convert.writeback
  split
  · exact rk_finish _ _ _ _
  · unfold SimdReg.writeV
    rk_gen

theorem rk_convTransfer (fmt : Forms.ScalarFP.Format) (size : Forms.ScalarFP.Convert.IntSize) (d : Fin 32)
    (n : BitVec 5) (unsigned merge : Bool) (fpcr : BitVec 64) (first last : Nat)
    (fraction : Forms.ScalarFP.Convert.Fraction size) :
    (Forms.ScalarFP.Convert.transfer (real := real) fmt size d n unsigned merge fpcr first last fraction).Raises
      seeFreeKinds := by
  unfold Forms.ScalarFP.Convert.transfer
  exact raises_bumps _ (.peek fun _ => .peek fun _ =>
    rk_lower _ _ (effRF_of_safe _ (Decode.ScalarFpSafety.intToFloatAt_safe _ _ _ _ _ _))
      (fun v => rk_convWriteback _ _ _ _ v))

theorem rk_toIntWriteback (size : Forms.ScalarFP.Convert.IntSize) (d : BitVec 5) (v : BitVec size.bits) :
    (Forms.ScalarFP.ToInt.writeback size d v).Raises seeFreeKinds := by
  unfold Forms.ScalarFP.ToInt.writeback
  rk_gen

theorem effRF_toIntConvertAt (fmt : Forms.ScalarFP.Format) (size : Forms.ScalarFP.Convert.IntSize) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) (mode : Forms.ScalarFP.ToFixed.Rounding) (fraction : Nat) :
    EffRF (Forms.ScalarFP.ToInt.convertAt (real := real) fmt size unsigned op fpcr mode fraction) := by
  cases size <;> exact effRF_of_safe _ (Decode.ScalarFpSafety.floatToInteger_safe _ _ _ _ _ _ _)

theorem rk_toIntTransfer (fmt : Forms.ScalarFP.Format) (size : Forms.ScalarFP.Convert.IntSize) (d : BitVec 5)
    (n : Fin 32) (unsigned : Bool) (fpcr : BitVec 64) (mode : Forms.ScalarFP.ToFixed.Rounding)
    (first last fraction : Nat) :
    (Forms.ScalarFP.ToInt.transfer (real := real) fmt size d n unsigned fpcr mode first last fraction).Raises
      seeFreeKinds := by
  unfold Forms.ScalarFP.ToInt.transfer
  exact raises_bumps _ (.peek fun _ =>
    rk_lower _ _ (effRF_toIntConvertAt _ _ _ _ _ _ _) (fun v => rk_toIntWriteback _ _ v))

end
end

private meta def convRule : Name → Option Name
  | ``Forms.ScalarFP.Convert.transfer => some ``rk_convTransfer
  | ``Forms.ScalarFP.ToInt.transfer => some ``rk_toIntTransfer
  | _ => none

/-- Close a raise-kind goal whose program head is a scalar integer/FP conversion transfer. -/
elab "conv_wrap" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.getAppFn.isConstOf ``Prog.Raises do throwError "conv_wrap: not a raise-kind goal"
  let p := t.getAppArgs.back!.consumeMData.headBeta
  let some h := p.getAppFn.constName? | throwError "conv_wrap: no constant head"
  let some rule := convRule h | throwError "conv_wrap: no rule for {h}"
  let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p))
  replaceMainGoal (← g'.apply (← mkConstWithFreshMVarLevels rule))

/-- The census loop with every conversion, multiply, kernel and FP-wrapper summary tried first. -/
macro "conv_rk_cases" : tactic =>
  `(tactic| (
    intro c hc
    intros
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | assumption | conv_wrap | neg_wrap | kern_wrap | fp_wrap | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)))

end IsaWitness.Std.Cycle.Proof.S3SeeRaisesConv
