/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CoreFrame

/-!
# `Release.TwoRun.ReadyCfgFrame`: `ImplementationParametersWellFormed` and `CensusReady` frames

The readiness atoms read only implementation parameters, feature flags and system registers, never
`SEE` or the general-purpose registers, so they are kept by `Register.SEE.set v` and by
`AddSubShift.writeX64 d x` (the frames of an ALU/UBFM step's decode prefix and write-back):
`implParams_seeSet`, `implParams_writeX64`, `census_seeSet`, `census_writeX64`.
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

private theorem census_congr {r r' : Regs}
    (hf : ∀ f, featureAt r' f = featureAt r f)
    (h : CensusReady r) (hd : DebugResourcesWellFormed r → DebugResourcesWellFormed r')
    (hp : PmuCountersWellFormed r → PmuCountersWellFormed r')
    (ha : PAMaxWellFormed r → PAMaxWellFormed r')
    (hz : ZeroBlockWellFormed r → ZeroBlockWellFormed r')
    (hb : BrbeRecordsWellFormed r → BrbeRecordsWellFormed r')
    (hr : RmeDependencies r → RmeDependencies r')
    (hm : MairEncodingsWellFormed r → MairEncodingsWellFormed r')
    (hg : GptConfigWellFormed r → GptConfigWellFormed r') : CensusReady r' :=
  { debugResources := hd h.debugResources
    pmuCounters := hp h.pmuCounters
    paMax := ha h.paMax
    zeroBlock := hz h.zeroBlock
    brbeRecords := hb h.brbeRecords
    rmeDependencies := hr h.rmeDependencies
    encoding :=
      { res0Walk := by
          unfold Res0WalkWellFormed; simp only [hf]; exact h.encoding.res0Walk
        mairEncodings := hm h.encoding.mairEncodings
        gptConfig := hg h.encoding.gptConfig
        realmEL2 := by unfold RealmEL2; simp only [hf]; exact h.encoding.realmEL2 } }

theorem implParams_seeSet (v : Int) (r : Regs) :
    ImplementationParametersWellFormed (Register.SEE.set v r) ↔
      ImplementationParametersWellFormed r := Iff.rfl

theorem census_seeSet (v : Int) (r : Regs) :
    CensusReady (Register.SEE.set v r) ↔ CensusReady r :=
  ⟨fun h => census_congr (r := Register.SEE.set v r) (r' := r) (fun _ => rfl) h id id id id id id
      id id,
    fun h => census_congr (r := r) (r' := Register.SEE.set v r) (fun _ => rfl) h id id id id id
      id id id⟩

theorem implParams_writeX64 (d : BitVec 5) (x : BitVec 64) (r : Regs) :
    ImplementationParametersWellFormed (Forms.Impl.Forms.AddSubShift.writeX64 d x r) ↔
      ImplementationParametersWellFormed r := by
  obtain ⟨g, hg⟩ := writeX64_eq d x r
  rw [hg]
  exact Iff.rfl

theorem census_writeX64 (d : BitVec 5) (x : BitVec 64) (r : Regs) :
    CensusReady (Forms.Impl.Forms.AddSubShift.writeX64 d x r) ↔ CensusReady r := by
  obtain ⟨g, hg⟩ := writeX64_eq d x r
  rw [hg]
  exact ⟨fun h => census_congr (r := { r with gpr := g }) (r' := r) (fun _ => rfl) h id id id id
      id id id id,
    fun h => census_congr (r := r) (r' := { r with gpr := g }) (fun _ => rfl) h id id id id id
      id id id⟩

end IsaWitness.Release.TwoRun
