module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Arithmetic
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Convert
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.ToInt
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.NaN
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Round
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Kernel
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.MinMax
public import IsaWitness.Forms.Kit.Raises.Data
public meta import Lean

/-!
# `rk_fp_lib_step`: one step on a `SafeRaises` goal (D694)

The FP library lemma for the effect tree's head when there is one, else `rk_fp_step` (the
library's own goal-shape stepper). Port of v10 `Cycle.Proof.S3SeeRaisesMore.sfp_lib_step` onto the
kit's `IsaWitness.Forms.Kit.Raises.Fp.Safety` library. `rk_walk` delegates `SafeRaises` goals here.
-/

open Lean Meta Elab Tactic
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Step
public section

meta def safeRule : Name → Option Name
  | ``Forms.ScalarFP.fpAdd => some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.fpAdd_safe
  | ``Forms.ScalarFP.fpSub => some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.fpSub_safe
  | ``Forms.ScalarFP.fpMul => some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.fpMul_safe
  | ``Forms.ScalarFP.fpDiv => some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.fpDiv_safe
  | ``Forms.ScalarFP.fpMulAdd => some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.fpMulAdd_safe
  | ``Forms.ScalarFP.Precision.convert =>
      some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.precisionConvert_safe
  | ``Forms.ScalarFP.Convert.integerToFloatAt =>
      some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.intToFloatAt_safe
  | ``Forms.ScalarFP.ToFixed.floatToIntegerScaled =>
      some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.floatToInteger_safe
  | ``Forms.ScalarFP.Compare.value => some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.compareValue_safe
  | ``Forms.ScalarFP.Sign.value => some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.sign_safe
  | ``Forms.ScalarFP.processNaNs => some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.processNaNs_safe
  | ``Forms.ScalarFP.processNaNs3 => some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.processNaNs3_safe
  | ``Forms.ScalarFP.processDenorms3 =>
      some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.processDenorms3_safe
  | ``Forms.ScalarFP.RoundIntegral.compute =>
      some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.roundIntegral_compute_safe
  | ``Forms.ScalarFP.RoundIntegralN.compute =>
      some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.roundIntegralN_compute_safe
  | ``Forms.ScalarFP.SimdFromFixed.compute =>
      some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.simdFromFixed_compute_safe
  | ``Forms.ScalarFP.ToInt.convertAt =>
      some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.toInt_convertAt_safe
  | ``Forms.ScalarFP.MinMax.value => some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.minMax_value_safe
  | ``Forms.ScalarFP.Precision.convertWithMode =>
      some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.precisionConvertWithMode_safe
  | ``Forms.ScalarFP.JavaScriptToInt.computation =>
      some ``IsaWitness.Forms.Kit.Raises.Fp.Safety.javaScriptToInt_computation_safe
  | _ => none


/-- One step on a `SafeRaises` goal: a library lemma by head, else the library's own stepper. -/
elab "rk_fp_lib_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.isAppOf ``IsaWitness.Forms.Kit.Raises.Fp.Safety.SafeRaises then
    let e := t.appArg!.consumeMData.headBeta
    if let some h := e.getAppFn.constName? then
      if let some rule := safeRule h then
        replaceMainGoal (← g.apply (← mkConstWithFreshMVarLevels rule))
        return
  evalTactic (← `(tactic| rk_fp_step))

end
-- rk_walk goals downstream treat SafeRaises as opaque, as before the kit exposed its body
-- (C1: @[expose] replaced import all). Unfolding it makes whnf blow up on ScalarFP forms.
attribute [irreducible] IsaWitness.Forms.Kit.Raises.Fp.Safety.SafeRaises

end IsaWitness.Forms.Kit.Raises.Fp.Step
