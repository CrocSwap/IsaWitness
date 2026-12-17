module
public import IsaWitness.Release.Export.LtbSealWitnessXStart
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
/-!
# The measured-ID card-entry state on a Cortex-X925 core of GB10 (burn-3 pre-review D4)

`LtbSealWitnessX.stS` is `LtbSealWitnessM.stS` with MIDR_EL1 = 0x410fd851 (Cortex-X925 r0p1) and
REVIDR_EL1 = 0, GB10 PE 5's values. The X925 and A725 decided-feature tables (`GB10Data`, 217 and
216 rows) differ only at FEAT_RPRFM (X925: false; A725: undecided, and the witness's unmeasured
choice is false), so the same feature vector serves both core types. It carries GB10's EL0 ID
registers as measured on all 20 cores (`CTR_EL0 = 0x9444c004`, `DCZID_EL0 = 0x4`, `CNTFRQ_EL0 =
1000000000`; OSWitness `docs/ledger-research/measure/m-idview.out`) and matches the GB10 profile on
PE 5, so it is on an X925 core of GB10 in OSWitness's pinned sense (`V1Cfg.gb10Chip F₀` at `F₀ :=
featureAt stS.regs`).
-/
@[expose] public section
namespace IsaWitness.Release.Export.LtbSealWitnessX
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

/-- GB10 PE 5, a Cortex-X925. -/
def x925Pe : Fin gb10.peCount := ⟨5, by decide⟩

/-- Every feature X925 decides, the witness feature vector (PE 0's, unmeasured = false) agrees. -/
private theorem x925_feat (f : Feature) (v : Bool) (h : (gb10.core x925Pe).implemented f = some v) :
    (witnessCore.implemented f).getD false = v := by
  revert v; cases f <;> decide

theorem matched : MatchesChipFull gb10 stS.regs := by
  refine ⟨x925Pe, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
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
    rw [getElem!_pos witnessFeatures _ bound, witnessFeatures, Vector.getElem_ofFn]
    simp only [inv]
    exact x925_feat f v h
  · intro n h
    change some 128 = some n at h
    cases h
    decide +kernel
  · intro n h
    change none = some n at h
    cases h

/-- The core is a Cortex-X925 (MIDR part number 0xd85). -/
theorem midr : stS.regs.bank_BitVec_64 .MIDR_EL1 = 0x410fd851#64 := by decide +kernel

end IsaWitness.Release.Export.LtbSealWitnessX
