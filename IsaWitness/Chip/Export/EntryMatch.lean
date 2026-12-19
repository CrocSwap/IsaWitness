/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
public import IsaWitness.Chip.Interface.EntryFirmware

public section
namespace IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Both GB10 core types specify the same SVE limit and leave the SME limit
unspecified. Identity and all decided feature bits must match one physical PE.
EL3 controls and readiness of the remaining registers are separate inputs. -/
theorem matchesChipFull_iff (r : Regs) :
    MatchesChipFull gb10 r ↔ (∃ i : Fin gb10.peCount, CoreMatches (core i) r) ∧
      Register.__max_implemented_sveveclen.get r = 128 := by
  have sve (i : Fin gb10.peCount) :
      (core i).microarchitecture.maxSveVectorBits = some 128 := by
    unfold core; split <;> rfl
  have sme (i : Fin gb10.peCount) :
      (core i).microarchitecture.maxSmeVectorBits = none := by
    unfold core; split <;> rfl
  constructor
  · rintro ⟨i, h, v, _⟩
    exact ⟨⟨i, h⟩, v 128 (sve i)⟩
  · rintro ⟨⟨i, h⟩, v⟩
    refine ⟨i, h, ?_, ?_⟩
    · intro n hn
      have e := Option.some.inj ((sve i).symm.trans hn)
      subst n
      exact v
    · intro n hn
      exact nomatch (sme i).symm.trans hn

end IsaWitness.Chip.GB10
