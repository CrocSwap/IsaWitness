module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
public import IsaWitness.Forms.Kit.Raises.Data
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack0
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack0
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack1
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack1
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack2
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack2
/-! Port of v10 `UserView.Decode.Forms.Internal.ScalarFpUnpackRaises` into the raises kit (D694). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Safety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

local macro "fp_safe_step" : tactic => `(tactic|
  first
    | assumption
    | exact safeRaises_pure _
    | exact True.intro
    | apply safeRaises_map
    | apply safeRaises_bind
    | apply safeRaises_refine
    | (intro)
    | (split)
    | dsimp (config := { failIfUnchanged := true }) only
    | simp (config := { failIfUnchanged :=
        true }) only [SafeRaises, Bind.bind, Functor.map, Pure.pure,
        IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.signal,
        IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.alternateFP,
        IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.markTinyRound,
        IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.markUnderflow,
        IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.ask,
        IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.sample])

local macro "fp_safe" : tactic => `(tactic| iterate 125 (try fp_safe_step))

variable {real : Type} [SailReal real]

theorem compareResult_safe {real : Type} [SailReal real] (fmt : Format)
    (a b : FPType × BitVec 1 × real) (signalAll : Bool) (ctrl : BitVec 64) :
    SafeRaises (Compare.result fmt a b signalAll ctrl) := by
  unfold Compare.result
  iterate 90 (try first | exact denorms_safe _ _ _ _ | fp_safe_step)

end IsaWitness.Forms.Kit.Raises.Fp.Safety
end
