/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserFpOnlyDefs

/-! # User L2 (M9) FP effects without explicit raises. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
namespace IsaWitness.Release.Export.UserAccess
set_option autoImplicit false

section
-- CORE: closure under sequencing and local early return.
variable {α β ρ : Type}

theorem FpOnly.bind {m : Effects α} {k : α → Effects β}
    (h : FpOnly m) (hk : ∀ a, FpOnly (k a)) : FpOnly (m >>= k) := by
  change FpOnly (m.bind k)
  induction m <;> simp only [Effects.bind, FpOnly] at * <;> first
    | contradiction
    | apply hk
    | exact ‹FpOnly _ → FpOnly _› h
    | intro v; apply_assumption; exact h v

theorem FpOnly.map {m : Effects α} {f : α → β}
    (h : FpOnly m) : FpOnly (f <$> m) :=
  FpOnly.bind (k := fun v => pure (f v)) h (fun _ => trivial)

theorem FpOnly.ite {c : Prop} [Decidable c] {x y : Effects α}
    (hx : FpOnly x) (hy : FpOnly y) : FpOnly (if c then x else y) := by
  split <;> assumption

theorem EarlyOnly.bind {m : Early ρ α} {k : α → Early ρ β}
    (h : EarlyOnly m) (hk : ∀ a, EarlyOnly (k a)) : EarlyOnly (m >>= k) := by
  change FpOnly (m.run >>= ExceptT.bindCont k)
  apply FpOnly.bind h
  intro v
  cases v with
  | error => trivial
  | ok a => exact hk a

theorem EarlyOnly.map {m : Early ρ α} {f : α → β}
    (h : EarlyOnly m) : EarlyOnly (f <$> m) := by
  exact EarlyOnly.bind (k := fun v => pure (f v)) h (fun _ => trivial)

theorem EarlyOnly.lift {m : Effects α} (h : FpOnly m) :
    EarlyOnly (Early.lift (result := ρ) m) :=
  FpOnly.map (f := Except.ok) h

theorem EarlyOnly.close {m : Early α α} (h : EarlyOnly m) : FpOnly (Early.close m) := by
  unfold Early.close
  apply FpOnly.bind h
  intro v
  cases v <;> trivial

theorem EarlyOnly.ite {c : Prop} [Decidable c] {x y : Early ρ α}
    (hx : EarlyOnly x) (hy : EarlyOnly y) : EarlyOnly (if c then x else y) := by
  split <;> assumption

theorem FpOnly.pure (a : α) : FpOnly (Pure.pure a) := trivial
theorem EarlyOnly.pure (a : α) : EarlyOnly (ρ := ρ) (Pure.pure a) := trivial
theorem EarlyOnly.exit (a : ρ) : EarlyOnly (α := α) (Early.exit a) := trivial
theorem FpOnly.sample {site : Nat} {g : Undef α} {hp : g.Pure}
    {r : site ∈ arithmeticChoiceSites} : FpOnly (Effects.sample site g hp r) := fun _ => trivial
theorem FpOnly.signal {e : FPExc} {fpcr : BitVec 64} :
    FpOnly (Effects.signal e fpcr) := trivial
theorem FpOnly.alt : FpOnly Effects.alternateFP := fun _ => trivial
theorem FpOnly.ask {q : ControlQuery} : FpOnly (Effects.ask q) := fun _ => trivial
theorem FpOnly.ufc : FpOnly Effects.markUnderflow := trivial
theorem FpOnly.tiny {b : Bool} : FpOnly (Effects.markTinyRound b) := trivial
end

/-- Exercise a real alternate and both continuations, including the underflow marker. -/
theorem bindEffects :
    ∃ (α β : Type) (m : Effects α) (k : α → Effects β),
      FpOnly m ∧ ∀ a, FpOnly (k a) := by
  refine ⟨Bool, Bool, .alternate (fun b => .pure b),
    fun b => .ufc (.pure (!b)), ?_, ?_⟩
  · exact fun _ => trivial
  · exact fun _ => trivial

theorem chooseEffects :
    ∃ (α : Type) (c : Prop) (_ : Decidable c) (x y : Effects α), FpOnly x ∧ FpOnly y := by
  exact ⟨Bool, 1 < (2 : Nat), inferInstance,
    .tinyRound true (.pure true), .ufc (.pure false), trivial, trivial⟩

end IsaWitness.Release.Export.UserAccess
