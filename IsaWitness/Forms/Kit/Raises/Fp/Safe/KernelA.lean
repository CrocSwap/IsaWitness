module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.ToInt
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Convert
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Round
public import IsaWitness.Forms.Kit.Raises.Data
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
import IsaWitness.Forms.Kit.Raises.Fp.Safe.NaN
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Kernel0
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
theorem ri_repack_safe (fmt sgn n fits fpcr) :
    SafeRaises (RoundIntegral.repack (real := real) fmt sgn n fits fpcr) := by
  unfold RoundIntegral.repack
  iterate 600 (try first | exact round_safe _ _ _ _ _ _ | exact unpackWithExceptions_safe _ _ _ _
                         | exact processNaN_safe _ _ _ _ _
                         _ | apply foldr_bump_safe | (intro _) | rk_fp_step | exact trivial
                           | (simp only [ExceptT.bindCont]; split) | (dsimp only))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem rn_zeroOrRound_safe (width size sgn n ok fpcr) :
    SafeRaises (RoundIntegralN.zeroOrRound (real := real) width size sgn n ok fpcr) := by
  unfold RoundIntegralN.zeroOrRound
  iterate 600 (try first | exact round_safe _ _ _ _ _ _ | exact unpackWithExceptions_safe _ _ _ _
                         | exact processNaN_safe _ _ _ _ _
                         _ | apply foldr_bump_safe | (intro _) | rk_fp_step | exact trivial
                           | (simp only [ExceptT.bindCont]; split) | (dsimp only))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem rn_invalid_safe (width size fpcr) :
    SafeRaises (RoundIntegralN.invalid width size fpcr) := by
  unfold RoundIntegralN.invalid
  iterate 600 (try first | exact unpackWithExceptions_safe _ _ _ _
                         | exact processNaN_safe _ _ _ _ _
                         _ | apply foldr_bump_safe | (intro _) | rk_fp_step | exact trivial
                           | (simp only [ExceptT.bindCont]; split) | (dsimp only))

end

#print axioms ri_repack_safe
#print axioms rn_zeroOrRound_safe
#print axioms rn_invalid_safe

end IsaWitness.Forms.Kit.Raises.Fp.Safety
