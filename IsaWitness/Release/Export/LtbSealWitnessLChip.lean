module
public import IsaWitness.Release.Export.LtbSealWitnessLStart
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
/-!
# The realistic-launch card-entry state matches GB10 (Doug D2052, D2083)

`LtbSealWitnessL.stS` carries GB10's EL0 ID registers as measured on all 20 cores (`CTR_EL0 =
0x9444c004`, `DCZID_EL0 = 0x4`, `CNTFRQ_EL0 = 1000000000`; OSWitness
`docs/ledger-research/measure/m-idview.out`) and matches the GB10 profile, so it is on a GB10 core
in OSWitness's pinned sense (`V1Cfg.gb10Chip F₀` at `F₀ := featureAt stS.regs`).
-/
@[expose] public section
namespace IsaWitness.Release.Export.LtbSealWitnessL
open IsaWitness.Std
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe witnessCore witnessFeatures)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem ctr : stS.regs.bank_BitVec_64 .CTR_EL0 = 0x9444c004#64 := by decide +kernel
theorem dczid : stS.regs.bank_BitVec_64 .DCZID_EL0 = 0x4#64 := by decide +kernel
theorem cntfrq : stS.regs.bank_BitVec_64 .CNTFRQ_EL0 = 1000000000#64 := by decide +kernel

theorem matched : MatchesChipFull gb10 stS.regs := by
  refine ⟨witnessPe, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b h
    change some _ = some b at h
    cases h
    unfold IsaWitness.Chip.RegisterBits.holds
    decide +kernel
  · intro b h
    change some _ = some b at h
    cases h
    unfold IsaWitness.Chip.RegisterBits.holds
    decide +kernel
  · intro f v h
    have bound : Sail.Int.toNatChecked (num_of_Feature f) < 259 := by
      cases f <;> decide
    have inv : Feature_of_num (Sail.Int.toNatChecked (num_of_Feature f)) = f := by
      cases f <;> rfl
    change witnessFeatures[Sail.Int.toNatChecked (num_of_Feature f)]! = v
    change witnessCore.implemented f = some v at h
    rw [getElem!_pos witnessFeatures _ bound, witnessFeatures, Vector.getElem_ofFn]
    simp only [inv, h, Option.getD_some]
  · intro n h
    change some 128 = some n at h
    cases h
    decide +kernel
  · intro n h
    change none = some n at h
    cases h

end IsaWitness.Release.Export.LtbSealWitnessL
#print axioms IsaWitness.Release.Export.LtbSealWitnessL.matched
#print axioms IsaWitness.Release.Export.LtbSealWitnessL.cntfrq
