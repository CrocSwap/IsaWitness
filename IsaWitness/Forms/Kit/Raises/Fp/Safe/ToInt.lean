module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.NaN
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack
public import IsaWitness.Forms.Kit.Raises.Data
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
meta import Lean.Elab.Tactic
/-! Port of v10 `UserView.Decode.Forms.Internal.ScalarFpToIntRaises` into the raises kit (D694). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Safety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem resultBumps_safe {α : Type} (sites : List Nat) (tail : Effects α) (safe : SafeRaises tail) :
    SafeRaises (ToFixed.resultBumps sites tail) := by
  induction sites with
  | nil => exact safe
  | cons site sites ih => exact ih

theorem finishing_safe (size : Format) (outcome : BitVec size.bits × Bool)
    (inexact : Bool) (ctrl : BitVec 64) : SafeRaises (ToFixed.finishing size outcome inexact ctrl) := by
  unfold ToFixed.finishing
  repeat' rk_fp_step

theorem fromUnpacked_safe {real : Type} [SailReal real] [SailReal.Laws real] (size : Format)
    (fraction : Nat) (mode : ToFixed.Rounding) (unsigned : Bool) (input : FPType × BitVec 1 × real)
    (ctrl : BitVec 64) : SafeRaises (ToFixed.fromUnpacked size fraction mode unsigned input ctrl) := by
  unfold ToFixed.fromUnpacked
  iterate 110 (try first | apply resultBumps_safe | exact finishing_safe _ _ _ _ | rk_fp_step)

theorem floatToInteger_safe {real : Type} [SailReal real] [SailReal.Laws real] (fmt size : Format)
    (fraction : Nat) (mode : ToFixed.Rounding) (unsigned : Bool) (source : BitVec fmt.bits)
    (ctrl : BitVec 64) : SafeRaises (ToFixed.floatToIntegerScaled (real := real) fmt size fraction mode unsigned source ctrl) := by
  unfold ToFixed.floatToIntegerScaled
  iterate 120 (try first | apply resultBumps_safe | exact fromUnpacked_safe _ _ _ _ _ _ |
    exact unpackWithExceptions_safe _ _ _ _ | rk_fp_step)


end IsaWitness.Forms.Kit.Raises.Fp.Safety
end
