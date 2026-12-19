/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserFpOnlyBind

/-! # User L2 (M9) FP effects without explicit raises. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
namespace IsaWitness.Release.Export.UserAccess
set_option autoImplicit false

section
variable {real : Type} [SailReal real] [SailReal.Laws real]

-- CORE: the early local exit and the normal rounding path both have FP-only effects.
variable (fmt : Format) (op : real) (input : RoundInput op)
  (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool)

theorem EarlyOnly.roundEarly :
    EarlyOnly (Forms.ScalarFP.roundEarly fmt op input fpcr rounding fpexc) := by
  unfold Forms.ScalarFP.roundEarly
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.tiny
    | apply FpOnly.ufc
    | apply FpOnly.ask
    | apply EarlyOnly.bind
    | apply EarlyOnly.map
    | apply EarlyOnly.ite
    | apply EarlyOnly.pure
    | apply EarlyOnly.exit
    | apply EarlyOnly.lift

theorem FpOnly.round :
    FpOnly (Forms.ScalarFP.round fmt op input fpcr rounding fpexc) :=
  EarlyOnly.close (EarlyOnly.roundEarly fmt op input fpcr rounding fpexc)
end

end IsaWitness.Release.Export.UserAccess
