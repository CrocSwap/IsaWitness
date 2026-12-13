module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.ToInt
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Convert
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Round
public import IsaWitness.Forms.Kit.Raises.Data
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.NaN
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.ToInt
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Kernel0
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.Kernel0
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Kernel1
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.Kernel1
/-! Port of v10 `Cycle.Proof.S3FpKernelSafe` into the raises kit (D694). -/

/-!
# `SafeRaises` for the FP round-to-integral, fixed-point and to-integer kernels

Every `Effects.raise` in these kernels is `Error_Undefined`: they raise nothing themselves. FP exceptions are
`fpException` nodes, and unpacking and rounding reuse the library lemmas (`unpackWithExceptions_safe`,
`floatToInteger_safe`, `intToFloatAt_safe`). Used by the S3 raise-kind census (`S3RaisesMore.safeRule`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Safety
set_option autoImplicit false

public section

variable {real : Type} [SailReal real] [SailReal.Laws real]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- `SafeRaises` for the round-to-integral (FRINT32/64) kernel. -/
theorem roundIntegralN_compute_safe (width size : RoundIntegralN.Width) (mode : ToFixed.Rounding)
    (op : BitVec width.format.bits) (fpcr : BitVec 64) :
    SafeRaises (RoundIntegralN.compute (real := real) width size mode op fpcr) := by
  unfold RoundIntegralN.compute RoundIntegralN.entrySites
  iterate 600 (try first | exact rn_complete_safe _ _ _ _ _ | exact unpackWithExceptions_safe _ _ _ _ | exact processNaN_safe _ _ _ _ _ _ | apply foldr_bump_safe | (intro _) | rk_fp_step | exact trivial | (simp only [ExceptT.bindCont]; split) | (dsimp only))

end

#print axioms roundIntegralN_compute_safe

end IsaWitness.Forms.Kit.Raises.Fp.Safety
