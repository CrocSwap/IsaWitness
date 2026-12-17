/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LineCert.Line
/-!
# `Release.Export.D2049.LineCert`: joint witnesses (D2189) for the generic LineCert run lemmas

A two-word line at PC 0, 4 with exit 8, over the step relation `stepPC` (PC + 4): every premise of
`runG_snoc`, `runG_unsnoc`, `line_prefix`, `line_all` and `line_fromR` holds together, with a real
run (`stepPC` has a successor at every state, so the progress premise of `line_fromR` holds).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.Export.D2049.LineCert
set_option autoImplicit false

/-- `s0` with PC `p`. -/
def at' (s0 : State) (p : BitVec 64) : State := { s0 with regs := { s0.regs with _PC := p } }

/-- One step: PC + 4. -/
def stepPC (s t : State) : Prop := t.regs._PC = s.regs._PC + 4

theorem step_at (s : State) : stepPC s (at' s (s.regs._PC + 4)) := rfl

theorem run1 : RunG stepPC 1 (at' default 0) (at' (at' default 0) 4) :=
  .succ (step_at (at' default 0)) (.zero _)

theorem run2 : RunG stepPC 2 (at' default 0) (at' (at' (at' default 0) 4) 8) :=
  .succ (step_at (at' default 0)) (.succ (step_at (at' (at' default 0) 4)) (.zero _))

private theorem body2 : ∀ (k : Nat) (s t : State), k + 1 < 2 →
    s.regs._PC = 0 + BitVec.ofNat 64 (4 * k) → (fun (_ : Nat) (_ : State) => True) k s →
    stepPC s t → t.regs._PC = 0 + BitVec.ofNat 64 (4 * (k + 1)) ∧
      (fun (_ : Nat) (_ : State) => True) (k + 1) t := by
  intro k s t hk hpc _ hst
  obtain rfl : k = 0 := by omega
  refine ⟨?_, trivial⟩
  rw [hst, hpc]
  decide

private theorem last2 : ∀ (s t : State), s.regs._PC = 0 + BitVec.ofNat 64 (4 * (2 - 1)) →
    (fun (_ : Nat) (_ : State) => True) (2 - 1) s → stepPC s t →
    t.regs._PC = 8 ∧ (fun (_ : State) => True) t := by
  intro s t hpc _ hst
  refine ⟨?_, trivial⟩
  rw [hst, hpc]
  decide

theorem w_runG_snoc : ∃ (step : State → State → Prop) (m : Nat) (s u t : State),
    RunG step m s u ∧ step u t :=
  ⟨stepPC, 0, at' default 0, at' default 0, _, .zero _, step_at _⟩

theorem w_runG_unsnoc : ∃ (step : State → State → Prop) (m : Nat) (s t : State),
    RunG step (m + 1) s t :=
  ⟨stepPC, 0, _, _, run1⟩

theorem w_line_prefix : ∃ (step : State → State → Prop) (base : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Q : State → Prop),
    (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t) ∧
    (∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t) ∧
    ∃ (m : Nat) (s t : State), RunG step m s t ∧ ∃ k, k + m < n ∧
      s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Inv k s ∧ Q s :=
  ⟨stepPC, 0, 2, fun _ _ => True, fun _ => True, body2, fun _ _ _ _ _ _ _ h => h,
    1, _, _, run1, 0, by decide, rfl, trivial, trivial⟩

theorem w_line_all : ∃ (step : State → State → Prop) (base ret : BitVec 64) (n : Nat), 0 < n ∧
    ∃ (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop),
    (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t) ∧
    (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t) ∧
    (∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t) ∧
    ∃ s, s.regs._PC = base ∧ Inv 0 s ∧ Q s ∧ ∃ t, RunG step n s t :=
  ⟨stepPC, 0, 8, 2, by decide, fun _ _ => True, fun _ => True, fun _ => True, body2, last2,
    fun _ _ _ _ _ _ _ h => h, _, rfl, trivial, trivial, _, run2⟩

theorem prog2 : StepProgG stepPC (LineI 0 2 8 (fun _ _ => True) (fun _ => True)) (InLine 0 2)
    (fun _ => True) := by
  intro pc s _ _ _ _
  exact ⟨_, step_at s⟩

theorem w_line_fromR : ∃ (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop),
    (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t) ∧
    (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t) ∧
    StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q ∧
    (∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t) ∧
    ∃ (j k : Nat) (s : State), k + j = n - 1 ∧ k < n ∧
      s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Inv k s ∧ Q s :=
  ⟨stepPC, 0, 8, 2, fun _ _ => True, fun _ => True, fun _ => True, body2, last2, prog2,
    fun _ _ _ _ _ _ _ h => h, 1, 0, at' default 0, rfl, by decide, rfl, trivial, trivial⟩

end IsaWitness.Release.Export.D2049.LineCert
