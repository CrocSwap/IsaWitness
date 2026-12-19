/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserFpOnlyUnpack
public import IsaWitness.Release.Export.UserFpOnlyRound

/-! # User L2 (M9) FP effects without explicit raises. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
namespace IsaWitness.Release.Export.UserAccess
set_option autoImplicit false

/-- The pure branch of result refinement has a value satisfying its predicate. -/
theorem refineResult_returns_witness :
    ∃ (α : Type) (p : α → Prop) (m : Effects α), m.Returns p :=
  ⟨Nat, (· = 1), .pure 1, Effects.ensures_pure rfl⟩

section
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
    | apply FpOnly.refineResult
    | apply FpOnly.unpackWithExceptions
    | apply FpOnly.unpack
    | apply FpOnly.processNaNs
    | apply FpOnly.processNaNs3
    | apply FpOnly.defaultNaN
    | apply FpOnly.processDenorms
    | apply FpOnly.processDenorms3
    | apply FpOnly.round
  all_goals exact fun _ => trivial
end

section
variable {real : Type} [SailReal real] [SailReal.Laws real]

-- CORE: structural checks through arithmetic and dependent rounding inputs.
theorem FpOnly.fpSub (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.fpSub (real := real) fmt a b fpcr exc) := by
  unfold Forms.ScalarFP.fpSub fpSubPrefix fpSubBody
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
    | apply FpOnly.refineResult
    | apply FpOnly.unpackWithExceptions
    | apply FpOnly.unpack
    | apply FpOnly.processNaNs
    | apply FpOnly.processNaNs3
    | apply FpOnly.defaultNaN
    | apply FpOnly.processDenorms
    | apply FpOnly.processDenorms3
    | apply FpOnly.round
  all_goals exact fun _ => trivial

theorem FpOnly.fpMul (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.fpMul (real := real) fmt a b fpcr) := by
  unfold Forms.ScalarFP.fpMul fpMulPrefix fpMulBody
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
    | apply FpOnly.refineResult
    | apply FpOnly.unpackWithExceptions
    | apply FpOnly.unpack
    | apply FpOnly.processNaNs
    | apply FpOnly.processNaNs3
    | apply FpOnly.defaultNaN
    | apply FpOnly.processDenorms
    | apply FpOnly.processDenorms3
    | apply FpOnly.round
  all_goals exact fun _ => trivial

theorem FpOnly.fpDiv (fmt : Format) (a b : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (Forms.ScalarFP.fpDiv (real := real) fmt a b fpcr) := by
  unfold Forms.ScalarFP.fpDiv fpDivPrefix fpDivBody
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
    | apply FpOnly.refineResult
    | apply FpOnly.unpackWithExceptions
    | apply FpOnly.unpack
    | apply FpOnly.processNaNs
    | apply FpOnly.processNaNs3
    | apply FpOnly.defaultNaN
    | apply FpOnly.processDenorms
    | apply FpOnly.processDenorms3
    | apply FpOnly.round
  all_goals exact fun _ => trivial

theorem FpOnly.fpMulAdd (fmt : Format) (a b c : BitVec fmt.bits) (fpcr : BitVec 64) (exc : Bool) :
    FpOnly (Forms.ScalarFP.fpMulAdd (real := real) fmt a b c fpcr exc) := by
  unfold Forms.ScalarFP.fpMulAdd fpMulAddPrefix fpMulAddBody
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
    | apply FpOnly.refineResult
    | apply FpOnly.unpackWithExceptions
    | apply FpOnly.unpack
    | apply FpOnly.processNaNs
    | apply FpOnly.processNaNs3
    | apply FpOnly.defaultNaN
    | apply FpOnly.processDenorms
    | apply FpOnly.processDenorms3
    | apply FpOnly.round
  all_goals exact fun _ => trivial
end

end IsaWitness.Release.Export.UserAccess
