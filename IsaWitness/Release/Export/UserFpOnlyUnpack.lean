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
variable {real : Type} [SailReal real]

-- CORE: structural effect bounds for each unpacking path.
theorem FpOnly.unpackBits (fmt : Format) (v : BitVec fmt.bits)
    (fpcr : BitVec 64) (exc bf : Bool) :
    FpOnly (Forms.ScalarFP.unpackBits (real := real) fmt v fpcr exc bf) := by
  unfold Forms.ScalarFP.unpackBits
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
  all_goals exact fun _ => trivial

theorem FpOnly.unpackBase (fmt : Format) (v : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.unpackBase (real := real) fmt v fpcr exc) := by
  unfold Forms.ScalarFP.unpackBase
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.unpackBits
  all_goals exact fun _ => trivial

theorem FpOnly.unpack (fmt : Format) (v : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.unpack (real := real) fmt v fpcr) := by
  unfold Forms.ScalarFP.unpack
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.unpackBits
    | apply FpOnly.unpackBase
  all_goals exact fun _ => trivial

theorem FpOnly.unpackWithExceptions (fmt : Format) (v : BitVec fmt.bits)
    (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.unpackWithExceptions (real := real) fmt v fpcr exc) := by
  unfold Forms.ScalarFP.unpackWithExceptions
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.unpackBits
    | apply FpOnly.unpackBase
    | apply FpOnly.unpack
  all_goals exact fun _ => trivial
end

section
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
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.dite
  all_goals exact fun _ => trivial

theorem FpOnly.processNaN (fmt : Format) (v : BitVec fmt.bits)
    (fpcr : BitVec 64) (b : Bool) (kind : FPType) (h : IsNaN kind) :
    FpOnly (Forms.ScalarFP.processNaN fmt v fpcr b kind h) := by
  unfold Forms.ScalarFP.processNaN
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.dite
    | apply FpOnly.defaultNaN
  all_goals exact fun _ => trivial

theorem FpOnly.processDenorms (fmt : Format) (a b : FPType) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.processDenorms fmt a b fpcr) := by
  unfold Forms.ScalarFP.processDenorms
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.dite
    | apply FpOnly.defaultNaN
    | apply FpOnly.processNaN
  all_goals exact fun _ => trivial

theorem FpOnly.processNaNs (fmt : Format) (a b : FPType) (u v : BitVec fmt.bits)
    (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.processNaNs fmt a b u v fpcr exc) := by
  unfold Forms.ScalarFP.processNaNs
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.dite
    | apply FpOnly.defaultNaN
    | apply FpOnly.processNaN
  all_goals exact fun _ => trivial

theorem FpOnly.processDenorms3 (fmt : Format) (a b c : FPType) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.processDenorms3 fmt a b c fpcr) := by
  unfold Forms.ScalarFP.processDenorms3
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.dite
    | apply FpOnly.defaultNaN
    | apply FpOnly.processNaN
  all_goals exact fun _ => trivial

theorem FpOnly.processNaNs3 (fmt : Format) (a b c : FPType) (u v w : BitVec fmt.bits)
    (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.processNaNs3 fmt a b c u v w fpcr exc) := by
  unfold Forms.ScalarFP.processNaNs3
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.bind
    | apply FpOnly.map
    | apply FpOnly.sample
    | apply FpOnly.pure
    | apply FpOnly.ite
    | apply FpOnly.signal
    | apply FpOnly.alt
    | apply FpOnly.dite
    | apply FpOnly.defaultNaN
    | apply FpOnly.processNaN
  all_goals exact fun _ => trivial
end

end IsaWitness.Release.Export.UserAccess
