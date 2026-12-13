module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.NaN
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
public import IsaWitness.Forms.Kit.Raises.Data
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
meta import Lean.Elab.Tactic
/-! Port of v10 `UserView.Decode.Forms.Internal.ScalarFpConvertRaises` into the raises kit (D694).
-/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Safety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem convertNaN_safe (src dst : Format) (x : BitVec src.bits) :
    SafeRaises (Precision.convertNaN src dst x) := True.intro

theorem unpackCV_safe {real : Type} [SailReal real] (src : Format)
    (x : BitVec src.bits) (ctrl : BitVec 64) :
    SafeRaises (Precision.unpackCV (real := real) src x ctrl) := by
  unfold Precision.unpackCV
  repeat' first | exact unpackBase_safe _ _ _ _ | rk_fp_step

theorem afterUnpack_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (src dst : Format) (op : BitVec src.bits) (ctrl : BitVec 64) (mode : Precision.Mode) :
    ∀ input, SafeRaises (Precision.afterUnpack (real := real) src dst op ctrl mode input) := by
  intro input
  unfold Precision.afterUnpack
  repeat' first | exact convertNaN_safe _ _ _ | rk_fp_step

theorem precisionConvert_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (src dst : Format) (op : BitVec src.bits) (ctrl : BitVec 64) :
    SafeRaises (Precision.convert (real := real) src dst op ctrl) := by
  unfold Precision.convert Precision.convertWithMode Precision.convertBody
  repeat' first | exact unpackCV_safe _ _ _ | exact afterUnpack_safe _ _ _ _ _ _ | rk_fp_step

theorem intToFloatAt_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (unsigned : Bool) (value : BitVec size.bits)
    (ctrl : BitVec 64) (fraction : Convert.Fraction size) :
    SafeRaises (Convert.integerToFloatAt (real := real) fmt size unsigned value ctrl fraction) := by
  unfold Convert.integerToFloatAt
  repeat' rk_fp_step


end IsaWitness.Forms.Kit.Raises.Fp.Safety
end
