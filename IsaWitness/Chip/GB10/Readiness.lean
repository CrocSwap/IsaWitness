/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10
public import IsaWitness.Chip.Readiness

@[expose] public section

/-! The hardware rows of the readiness census for GB10. -/
open ArmFull ArmFull.Functions IsaWitness.Std

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 20000

/-- The chip discharges hardware census fields. The firmware and operating system supply
the programmed MAIR registers. -/
theorem gb10_discharges_census {r : Regs} (h : MatchesChipCensus gb10 r)
    (attrs : MairEncodingsWellFormed r) : CensusReady r := by
  have full := h.full
  have rows := matchesChip_of_full full
  have noBrbe : featureAt r .FEAT_BRBE = false :=
    featureAt_of_commonFeature rows (by decide)
  have noRme : featureAt r .FEAT_RME = false :=
    featureAt_of_commonFeature rows (by decide)
  have noDebug89 : featureAt r .FEAT_Debugv8p9 = false :=
    featureAt_of_commonFeature rows (by decide)
  have noD128 : featureAt r .FEAT_D128 = false :=
    featureAt_of_commonFeature rows (by decide)
  have noMte4 : featureAt r .FEAT_MTE4 = false :=
    featureAt_of_commonFeature rows (by decide)
  have walk : Res0WalkWellFormed r := by simp [Res0WalkWellFormed, noD128, noMte4]
  obtain ⟨i, _, _, model⟩ := h
  have hp : (gb10.core i).microarchitecture.physicalAddressBits = some 40 :=
    (by decide : ∀ j, (gb10.core j).microarchitecture.physicalAddressBits = some 40) i
  have hd : (gb10.core i).microarchitecture.debugResources = some ⟨6, 4, 2⟩ := by
    show (core i).microarchitecture.debugResources = _
    unfold core
    split <;> rfl
  have hz : (gb10.core i).zeroBlockLogWords = some 4#4 := by
    show (core i).zeroBlockLogWords = _
    unfold CoreProfile.zeroBlockLogWords core
    split <;> rfl
  have hc := model.debugResources _ hd
  have hLimit : debugCountLimit r = 16 := by simp [debugCountLimit, noDebug89]
  refine ⟨hc.wellFormed (by decide) (by simp [hLimit]) (by decide) (by simp [hLimit])
      (by decide) (by decide) (fun _ => ?_), ?_, model.paMax hp (by decide),
    model.zeroBlockWellFormed hz (by decide) (fun _ => by decide), ?_, ?_, ⟨walk, attrs, ?_, ?_⟩⟩
  · change Register.__num_ctx_breakpoints.get r ≤ 2
    rcases hc.2.2 with e | e <;> rw [e] <;> decide
  · have known : ∀ j : Fin gb10.peCount, (gb10.core j).microarchitecture.pmuEventCounterCounts =
        some (if x925ByPe[j] then [6, 31] else [6, 20]) := by decide
    apply model.pmuWellFormed (known i)
    split <;> decide
  · simp [BrbeRecordsWellFormed, noBrbe]
  · simp [RmeDependencies, noRme]
  · simp [GptConfigWellFormed, noRme]
  · simp [RealmEL2, noRme]


end IsaWitness.Chip.GB10
