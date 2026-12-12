/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyBind
public import IsaWitness.Std.Forms.ScalarFP.Special
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
public section

-- CORE: dependent branches retain the validity proof for the selected NaN.
theorem FpOnly.dite {α : Type} {c : Prop} [Decidable c] {x : c → Effects α} {y : ¬c → Effects α}
    (hx : ∀ h, FpOnly (x h)) (hy : ∀ h, FpOnly (y h)) :
    FpOnly (if h : c then x h else y h) := by
  split
  · apply hx
  · apply hy

theorem FpOnly.defaultNaN (fmt : Format) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.defaultNaN fmt fpcr) := by
  unfold Forms.ScalarFP.defaultNaN
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite
  all_goals exact fun _ => trivial

theorem FpOnly.processNaN (fmt : Format) (v : BitVec fmt.bits) (fpcr : BitVec 64) (b : Bool) (kind : FPType) (h : IsNaN kind) :
    FpOnly (Forms.ScalarFP.processNaN fmt v fpcr b kind h) := by
  unfold Forms.ScalarFP.processNaN
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.defaultNaN
  all_goals exact fun _ => trivial

theorem FpOnly.processDenorms (fmt : Format) (a b : FPType) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.processDenorms fmt a b fpcr) := by
  unfold Forms.ScalarFP.processDenorms
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.defaultNaN | apply FpOnly.processNaN
  all_goals exact fun _ => trivial

theorem FpOnly.processNaNs (fmt : Format) (a b : FPType) (u v : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.processNaNs fmt a b u v fpcr exc) := by
  unfold Forms.ScalarFP.processNaNs
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.defaultNaN | apply FpOnly.processNaN
  all_goals exact fun _ => trivial

theorem FpOnly.processDenorms3 (fmt : Format) (a b c : FPType) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.processDenorms3 fmt a b c fpcr) := by
  unfold Forms.ScalarFP.processDenorms3
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.defaultNaN | apply FpOnly.processNaN
  all_goals exact fun _ => trivial

theorem FpOnly.processNaNs3 (fmt : Format) (a b c : FPType) (u v w : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.processNaNs3 fmt a b c u v w fpcr exc) := by
  unfold Forms.ScalarFP.processNaNs3
  with_reducible repeat' first | (intro) | apply FpOnly.bind | apply FpOnly.map | apply FpOnly.sample | apply FpOnly.pure | apply FpOnly.ite | apply FpOnly.signal | apply FpOnly.alt | apply FpOnly.dite | apply FpOnly.defaultNaN | apply FpOnly.processNaN
  all_goals exact fun _ => trivial

end
end IsaWitness.Std.Cycle.Proof

