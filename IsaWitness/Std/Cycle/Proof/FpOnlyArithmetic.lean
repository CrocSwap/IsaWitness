/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyBind
public import IsaWitness.Std.Forms.ScalarFP.Arithmetic
public import IsaWitness.Std.Cycle.Proof.FpOnlyUnpack
public import IsaWitness.Std.Cycle.Proof.FpOnlySpecial
public import IsaWitness.Std.Cycle.Proof.FpOnlyRound
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
public section
variable {real : Type} [SailReal real] [SailReal.Laws real]

-- CORE: adding a checked value does not change the exception structure.
theorem FpOnly.refineResult {α : Type} {p : α → Prop} {m : Effects α}
    {h : m.Returns p} (hm : FpOnly m) : FpOnly (m.refineResult h) := by
  induction m <;> simp only [Effects.refineResult, FpOnly] at * <;> first
    | contradiction
    | trivial
    | (intro v; apply_assumption; exact hm v)
    | (apply_assumption; exact hm)

theorem FpOnly.fpAdd (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.fpAdd (real := real) fmt a b fpcr exc) := by
  unfold Forms.ScalarFP.fpAdd fpAddPrefix fpAddBody
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.refineResult | apply FpOnly.unpackWithExceptions | apply FpOnly.unpack | apply FpOnly.processNaNs | apply FpOnly.processNaNs3 | apply FpOnly.defaultNaN | apply FpOnly.processDenorms | apply FpOnly.processDenorms3 | apply FpOnly.round
  all_goals exact fun _ => trivial

end
end IsaWitness.Std.Cycle.Proof

