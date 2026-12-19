/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.DeploymentProfile
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Cycle.Interface.CycleStmt

public section
namespace IsaWitness.Chip.GB10.EntryProfile
open IsaWitness.Std (featureAt)
set_option autoImplicit false

/-- A feature every GB10 core decides the same way. -/
theorem feat {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) (f : ArmFull.Feature) (v : Bool)
    (h : ∀ i, (core i).implemented f = some v) : featureAt r f = v := by
  obtain ⟨i, p, _⟩ := m
  exact p.2.2 f v (h i)

theorem params {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) :
    IsaWitness.Std.ImplementationParametersWellFormed r := by
  have sme := feat m .FEAT_SME false (fun i => by unfold core; split <;> rfl)
  have fa := feat m .FEAT_SME_FA64 false (fun i => by unfold core; split <;> rfl)
  obtain ⟨i, _, impl⟩ := m
  have len := impl.1 128 (by
    change (core i).microarchitecture.maxSveVectorBits = _
    unfold core; split <;> rfl)
  simp only [IsaWitness.Std.ImplementationParametersWellFormed,
    IsaWitness.Std.maximumNonStreamingVectorLength, fa, sme, len, Bool.false_eq_true, ite_false,
    false_implies, and_true]
  exact List.mem_cons_self

theorem syncCfg {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) :
    IsaWitness.Std.UserView.CycleSynchronousEntryConfig r :=
  ⟨⟨feat m .FEAT_AA64EL0 true (fun i => by unfold core; split <;> rfl),
    feat m .FEAT_AA32EL0 false (fun i => by unfold core; split <;> rfl),
    ⟨feat m .FEAT_AA32EL1 false (fun i => by unfold core; split <;> rfl),
     feat m .FEAT_AA32EL2 false (fun i => by unfold core; split <;> rfl),
     feat m .FEAT_AA32EL3 false (fun i => by unfold core; split <;> rfl)⟩,
    feat m .FEAT_SME false (fun i => by unfold core; split <;> rfl),
    feat m .FEAT_RME false (fun i => by unfold core; split <;> rfl),
    feat m .FEAT_PFAR false (fun i => by unfold core; split <;> rfl),
    feat m .FEAT_BRBE false (fun i => by unfold core; split <;> rfl),
    feat m .FEAT_GCS false (fun i => by unfold core; split <;> rfl),
    params m⟩,
   feat m .FEAT_TME false (fun i => by unfold core; split <;> rfl),
   feat m .FEAT_NV2 false (fun i => by unfold core; split <;> rfl)⟩

end IsaWitness.Chip.GB10.EntryProfile
end
