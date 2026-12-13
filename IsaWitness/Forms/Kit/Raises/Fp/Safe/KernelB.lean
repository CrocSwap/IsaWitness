module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.ToInt
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Convert
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Round
public import IsaWitness.Forms.Kit.Raises.Data
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
import IsaWitness.Forms.Kit.Raises.Fp.Safe.NaN
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Kernel0
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.KernelA
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.KernelA2
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.KernelA3
/-! Port of v10 `Cycle.Proof.S3FpKernelSafe` into the raises kit (D694). -/

/-!
# `SafeRaises` for the FP round-to-integral, fixed-point and to-integer kernels

Every `Effects.raise` in these kernels is `Error_Undefined`: they raise nothing themselves. FP
exceptions are
`fpException` nodes, and unpacking and rounding reuse the library lemmas
(`unpackWithExceptions_safe`,
`floatToInteger_safe`, `intToFloatAt_safe`). Used by the S3 raise-kind census
(`S3RaisesMore.safeRule`).
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl.Forms.ScalarFP
    IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Safety
set_option autoImplicit false

@[expose] public section

variable {real : Type} [Model.SailReal real] [Model.SailReal.Laws real]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem ri_finiteResult_safe (fmt mode exactInexact fpcr sgn value fits) :
    SafeRaises (RoundIntegral.finiteResult (real := real) fmt mode exactInexact fpcr sgn value fits)
        := by
  unfold RoundIntegral.finiteResult
  iterate 600 (try first | exact ri_repack_safe _ _ _ _ _ | exact unpackWithExceptions_safe _ _ _ _
                         | exact processNaN_safe _ _ _ _ _ _
                         | apply foldr_bump_safe | (intro _) | rk_fp_step | exact trivial
                           | (simp only [ExceptT.bindCont]; split) | (dsimp only))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem rn_finite_safe (width size mode sgn value fpcr) :
    SafeRaises (RoundIntegralN.finite (real := real) width size mode sgn value fpcr) := by
  unfold RoundIntegralN.finite
  iterate 600 (try first | exact rn_zeroOrRound_safe _ _ _ _ _ _ | exact rn_invalid_safe _ _ _
                         | exact unpackWithExceptions_safe _ _ _ _
                         | exact processNaN_safe _ _ _ _ _ _ | apply foldr_bump_safe | (intro _)
                           | rk_fp_step | exact trivial | (simp only [ExceptT.bindCont]; split)
                                        | (dsimp only))

end

#print axioms ri_finiteResult_safe
#print axioms rn_finite_safe

end IsaWitness.Forms.Kit.Raises.Fp.Safety
