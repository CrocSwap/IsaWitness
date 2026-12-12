/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyBind
public import IsaWitness.Std.Forms.ScalarFP.Unpack
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
public section
variable {real : Type} [SailReal real]

-- CORE: structural effect bounds for each unpacking path.
theorem FpOnly.unpackBits (fmt : Format) (v : BitVec fmt.bits) (fpcr : BitVec 64) (exc bf : Bool) :
    FpOnly (Forms.ScalarFP.unpackBits (real := real) fmt v fpcr exc bf) := by
  unfold Forms.ScalarFP.unpackBits
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt
  all_goals exact fun _ => trivial

theorem FpOnly.unpackBase (fmt : Format) (v : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.unpackBase (real := real) fmt v fpcr exc) := by
  unfold Forms.ScalarFP.unpackBase
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.unpackBits
  all_goals exact fun _ => trivial

theorem FpOnly.unpack (fmt : Format) (v : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.unpack (real := real) fmt v fpcr) := by
  unfold Forms.ScalarFP.unpack
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.unpackBits | apply FpOnly.unpackBase
  all_goals exact fun _ => trivial

theorem FpOnly.unpackWithExceptions (fmt : Format) (v : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.unpackWithExceptions (real := real) fmt v fpcr exc) := by
  unfold Forms.ScalarFP.unpackWithExceptions
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.unpackBits | apply FpOnly.unpackBase | apply FpOnly.unpack
  all_goals exact fun _ => trivial

end
end IsaWitness.Std.Cycle.Proof

