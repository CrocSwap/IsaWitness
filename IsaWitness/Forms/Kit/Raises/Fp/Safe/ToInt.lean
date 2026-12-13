module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.NaN
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
public import IsaWitness.Forms.Kit.Raises.Data
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
meta import Lean.Elab.Tactic
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.ToInt0
import IsaWitness.Forms.Kit.Raises.Fp.Safe.ToInt0
/-! Port of v10 `UserView.Decode.Forms.Internal.ScalarFpToIntRaises` into the raises kit (D694). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Safety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem floatToInteger_safe {real : Type} [SailReal real] [SailReal.Laws real] (fmt size : Format)
    (fraction : Nat) (mode : ToFixed.Rounding) (unsigned : Bool) (source : BitVec fmt.bits)
    (ctrl : BitVec 64) : SafeRaises (ToFixed.floatToIntegerScaled (real :=
        real) fmt size fraction mode unsigned source ctrl) := by
  unfold ToFixed.floatToIntegerScaled
  iterate 120 (try first | apply resultBumps_safe | exact fromUnpacked_safe _ _ _ _ _ _ |
    exact unpackWithExceptions_safe _ _ _ _ | rk_fp_step)


end IsaWitness.Forms.Kit.Raises.Fp.Safety
end
