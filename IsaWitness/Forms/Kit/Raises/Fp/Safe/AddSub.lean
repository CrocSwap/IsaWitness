module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.NaN
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
public import IsaWitness.Forms.Kit.Raises.Data
/-! Port of v10 `UserView.Decode.Forms.Internal.ScalarFpAddSubRaises` into the raises kit (D694). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Safety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem fpAdd_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    SafeRaises (fpAdd (real := real) fmt op1 op2 ctrl fpexc) := by
  unfold fpAdd fpAddPrefix fpAddBody
  repeat' first
    | exact processNaNs_safe _ _ _ _ _ _ _
    | exact processNaNs3_safe _ _ _ _ _ _ _ _ _
    | exact processDenorms3_safe _ _ _ _ _
    | rk_fp_step

theorem fpSub_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    SafeRaises (fpSub (real := real) fmt op1 op2 ctrl fpexc) := by
  unfold fpSub fpSubPrefix fpSubBody
  repeat' first
    | exact processNaNs_safe _ _ _ _ _ _ _
    | exact processNaNs3_safe _ _ _ _ _ _ _ _ _
    | exact processDenorms3_safe _ _ _ _ _
    | rk_fp_step

end IsaWitness.Forms.Kit.Raises.Fp.Safety
end
