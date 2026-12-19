/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.DeploymentProfile
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Cycle.Interface.CycleStmt

public section
namespace IsaWitness.Chip.GB10
open IsaWitness.Std (featureAt)
set_option autoImplicit false

theorem midrByCore (i : Fin gb10.peCount) :
    physicalMidr i.val = some (if x925ByPe[i] then midrX925 else midrA725) := by
  revert i
  decide +kernel

/-- A feature every GB10 core decides the same way. -/
theorem gb10Feat {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) (f : ArmFull.Feature) (v : Bool)
    (h : ∀ i, (core i).implemented f = some v) : featureAt r f = v := by
  obtain ⟨i, p, _⟩ := m
  exact p.2.2 f v (h i)

theorem gb10_params {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) :
    IsaWitness.Std.ImplementationParametersWellFormed r := by
  have sme := gb10Feat m .FEAT_SME false (fun i => by unfold core; split <;> rfl)
  have fa := gb10Feat m .FEAT_SME_FA64 false (fun i => by unfold core; split <;> rfl)
  obtain ⟨i, _, impl⟩ := m
  have len := impl.1 128 (by
    change (core i).microarchitecture.maxSveVectorBits = _
    unfold core; split <;> rfl)
  simp only [IsaWitness.Std.ImplementationParametersWellFormed,
    IsaWitness.Std.maximumNonStreamingVectorLength, fa, sme, len, Bool.false_eq_true, ite_false,
    false_implies, and_true]
  exact List.mem_cons_self

theorem gb10_syncCfg {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) :
    IsaWitness.Std.UserView.CycleSynchronousEntryConfig r :=
  ⟨⟨gb10Feat m .FEAT_AA64EL0 true (fun i => by unfold core; split <;> rfl),
    gb10Feat m .FEAT_AA32EL0 false (fun i => by unfold core; split <;> rfl),
    ⟨gb10Feat m .FEAT_AA32EL1 false (fun i => by unfold core; split <;> rfl),
     gb10Feat m .FEAT_AA32EL2 false (fun i => by unfold core; split <;> rfl),
     gb10Feat m .FEAT_AA32EL3 false (fun i => by unfold core; split <;> rfl)⟩,
    gb10Feat m .FEAT_SME false (fun i => by unfold core; split <;> rfl),
    gb10Feat m .FEAT_RME false (fun i => by unfold core; split <;> rfl),
    gb10Feat m .FEAT_PFAR false (fun i => by unfold core; split <;> rfl),
    gb10Feat m .FEAT_BRBE false (fun i => by unfold core; split <;> rfl),
    gb10Feat m .FEAT_GCS false (fun i => by unfold core; split <;> rfl),
    gb10_params m⟩,
   gb10Feat m .FEAT_TME false (fun i => by unfold core; split <;> rfl),
   gb10Feat m .FEAT_NV2 false (fun i => by unfold core; split <;> rfl)⟩

theorem gb10_lse2 {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) :
    featureAt r .FEAT_LSE2 = true :=
  gb10Feat m .FEAT_LSE2 true (fun i => by unfold core; split <;> rfl)

theorem gb10_mte2 {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) :
    featureAt r .FEAT_MTE2 = false :=
  gb10Feat m .FEAT_MTE2 false (fun i => by unfold core; split <;> rfl)

theorem X925_RME : implementedX925 .FEAT_RME = some false := rfl
theorem X925_HAFDBS : implementedX925 .FEAT_HAFDBS = some true := rfl
theorem X925_HAFT : implementedX925 .FEAT_HAFT = some false := rfl
theorem A725_RME : implementedA725 .FEAT_RME = some false := rfl
theorem A725_HAFDBS : implementedA725 .FEAT_HAFDBS = some true := rfl
theorem A725_HAFT : implementedA725 .FEAT_HAFT = some false := rfl

end IsaWitness.Chip.GB10
end
