/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyBind
public import IsaWitness.Std.Forms.ScalarFP.Round
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
public section
variable {real : Type} [SailReal real] [SailReal.Laws real]

-- CORE: the early local exit and the normal rounding path both have FP-only effects.
variable (fmt : Format) (op : real) (input : RoundInput op)
  (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool)

theorem EarlyOnly.roundEarly :
    EarlyOnly (Forms.ScalarFP.roundEarly fmt op input fpcr rounding fpexc) := by
  unfold Forms.ScalarFP.roundEarly
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.tiny | apply FpOnly.ufc | apply FpOnly.ask | apply EarlyOnly.bind | apply EarlyOnly.map | apply EarlyOnly.ite | apply EarlyOnly.pure | apply EarlyOnly.exit | apply EarlyOnly.lift

theorem FpOnly.round :
    FpOnly (Forms.ScalarFP.round fmt op input fpcr rounding fpexc) :=
  EarlyOnly.close (EarlyOnly.roundEarly fmt op input fpcr rounding fpexc)

end
end IsaWitness.Std.Cycle.Proof

