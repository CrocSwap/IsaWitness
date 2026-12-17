import IsaWitness.Release.Export.LineCert.Run
/-! reviewer-2 MED plant: a two-successor step where one branch leaves the line. The existential
run conclusion (line_fromR's) holds through the good branch; the universal one (line_all's) is
false, so line_all's `hlast` cannot be discharged for it. -/
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Release.Export.LineCert
namespace MedPlant

def at' (s0 : State) (pc : BitVec 64) : State := { s0 with regs := { s0.regs with _PC := pc } }

/-- From PC 0 the step goes to PC 4 (the exit) OR to PC 8 (off the line). -/
def step (s t : State) : Prop := s.regs._PC = 0 ∧ (t.regs._PC = 4 ∨ t.regs._PC = 8)

theorem exists_run (s0 : State) : ∃ t, RunG step 1 (at' s0 0) t ∧ t.regs._PC = 4 :=
  ⟨at' s0 4, .succ ⟨rfl, Or.inl rfl⟩ (.zero _), rfl⟩

theorem not_all (s0 : State) : ¬ ∀ t, RunG step 1 (at' s0 0) t → t.regs._PC = 4 := by
  intro h
  have := h (at' s0 8) (.succ ⟨rfl, Or.inr rfl⟩ (.zero _))
  exact absurd this (show (8 : BitVec 64) ≠ 4 by decide)

/-- line_all's `hlast` (n = 1, base = 0, ret = 4, Inv, Fin trivial) is false for this step. -/
theorem hlast_fails (s0 : State) :
    ¬ ∀ s t, s.regs._PC = 0#64 + BitVec.ofNat 64 (4 * (1 - 1)) → True → step s t →
      t.regs._PC = 4 ∧ True := by
  intro h
  have := (h (at' s0 0) (at' s0 8) rfl trivial ⟨rfl, Or.inr rfl⟩).1
  exact absurd this (show (8 : BitVec 64) ≠ 4 by decide)

end MedPlant
