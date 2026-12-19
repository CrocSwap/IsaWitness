/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.EntryCore
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
public import IsaWitness.Chip.Interface.EntryFirmware
public import IsaWitness.Cycle.Interface.SeeReset
import IsaWitness.Chip.GB10.EntryProfile

public section
namespace IsaWitness.Chip.GB10
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Regime
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Clearing SEE preserves the masked identity, feature bits and vector limits. -/
theorem matchedAtReset {s : State} (m : MatchesChipFull gb10 s.regs) :
    MatchesChipFull gb10 (seeReset s).regs := by
  obtain ⟨i, ⟨midr, rev, features⟩, sve, sme⟩ := m
  exact ⟨i, ⟨midr, rev, features⟩, sve, sme⟩

/-- The matched processor supplies the cycle's core conditions after SEE reset. -/
theorem entryCore (s : State) (m : MatchesChipFull gb10 s.regs) : EntryCore (seeReset s) := by
  have h := matchedAtReset m
  obtain ⟨live, tme, _⟩ := EntryProfile.syncCfg h
  refine ⟨⟨live, ?_, tme, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact EntryProfile.feat h .FEAT_NMI false (fun i => by unfold core; split <;> rfl)
  · exact EntryProfile.feat h .FEAT_RAS true (fun i => by unfold core; split <;> rfl)
  · intro rme
    exact Bool.noConfusion (live.2.2.2.2.1.symm.trans rme)
  · change (featureAt (seeReset s).regs .FEAT_AA64EL3 ||
      featureAt (seeReset s).regs .FEAT_AA32EL3) = true
    rw [EntryProfile.feat h .FEAT_AA64EL3 true (fun i => by unfold core; split <;> rfl)]
    rfl
  · rintro (hv | ha)
    · exact Bool.noConfusion ((EntryProfile.feat h .FEAT_LS64_V false
        (fun i => by unfold core; split <;> rfl)).symm.trans hv)
    · exact Bool.noConfusion ((EntryProfile.feat h .FEAT_LS64_ACCDATA false
        (fun i => by unfold core; split <;> rfl)).symm.trans ha)
  · exact EntryProfile.feat h .FEAT_MTE_STORE_ONLY false (fun i => by unfold core; split <;> rfl)
  · intro _
    exact EntryProfile.feat h .FEAT_PAuth2 true (fun i => by unfold core; split <;> rfl)

/-- The non-secure regime needs the firmware's NS bit in addition to the core facts. -/
theorem nonSecureAtReset {s : State} (h : EntryCore (seeReset s)) (fw : EntryFirmware s.regs) :
    NonSecureCycle (seeReset s).regs :=
  ⟨h.intCfg.1.2.2.2.2.1, h.el3, fw.ns⟩

end IsaWitness.Chip.GB10
