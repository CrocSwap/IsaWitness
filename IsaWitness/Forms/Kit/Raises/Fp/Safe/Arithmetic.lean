module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.NaN
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
public import IsaWitness.Forms.Kit.Raises.Data
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.AddSub
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.MulDiv
/-! Port of v10 `UserView.Decode.Forms.Internal.ScalarFpArithmeticRaises` into the raises kit (D694). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Safety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem fpMulAdd_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (addend op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    SafeRaises (fpMulAdd (real := real) fmt addend op1 op2 ctrl fpexc) := by
  unfold fpMulAdd fpMulAddPrefix fpMulAddBody
  repeat' first
    | exact processNaNs_safe _ _ _ _ _ _ _
    | exact processNaNs3_safe _ _ _ _ _ _ _ _ _
    | exact processDenorms3_safe _ _ _ _ _
    | rk_fp_step

end IsaWitness.Forms.Kit.Raises.Fp.Safety
end
