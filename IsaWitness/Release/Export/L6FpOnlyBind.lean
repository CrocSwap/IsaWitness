/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6AccessDecode

/-! # L6 L2 (M9) FP effects without explicit raises. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
namespace IsaWitness.Release.Export.L6Access
set_option autoImplicit false

def FpOnly {α : Type} (m : Effects α) : Prop :=
  match m with
  | .pure _ => True
  | .alternate k | .query _ k => ∀ b, FpOnly (k b)
  | .ufc k | .tinyRound _ k | .bump _ k | .fpException _ _ k => FpOnly k
  | .choose _ _ _ _ k => ∀ v, FpOnly (k v)
  | .raise _ => False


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

def EarlyOnly (m : Early ρ α) : Prop := FpOnly m.run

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

end IsaWitness.Release.Export.L6Access
