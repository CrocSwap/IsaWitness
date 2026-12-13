module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
public import IsaWitness.Forms.Kit.Raises.Data
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack0
import IsaWitness.Forms.Kit.Raises.Fp.Safe.Unpack0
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

theorem unpack_safe (fmt : Format) (op : BitVec fmt.bits) (ctrl : BitVec 64) :
    SafeRaises (unpack (real := real) fmt op ctrl) := by
  unfold unpack
  iterate 60 (try first | exact unpackBase_safe _ _ _ _ | fp_safe_step)

theorem unpackWithExceptions_safe (fmt : Format) (op : BitVec fmt.bits)
    (ctrl : BitVec 64) (except : Bool) :
    SafeRaises (unpackWithExceptions (real := real) fmt op ctrl except) := by
  unfold unpackWithExceptions
  iterate 60 (try first | exact unpackBase_safe _ _ _ _ | fp_safe_step)


end IsaWitness.Forms.Kit.Raises.Fp.Safety
end
