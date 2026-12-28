/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Chip.Export.DeploymentFacts
/-! Register-only premises evaluated on `Synthetic.st.regs`. -/


@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Release.Instruction.Atomic.Synthetic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

namespace IsaWitness.Release.Export.CyclePremises

theorem pcZero : st.regs._PC = 0#64 := rfl
theorem noStep : st.regs.PSTATE.SS = 0#1 := rfl
theorem hnoReset : BttNotReset st.regs := entry.1.1.btt
theorem hnoIllegal : st.regs.PSTATE.IL = 0#1 := rfl
theorem btypeZero : st.regs.PSTATE.BTYPE = 0#2 := rfl
theorem syncCfg : UserView.CycleSynchronousEntryConfig st.regs := entry.2.1.1
theorem nonSecure : UserView.NonSecureCycle st.regs := secure
theorem chipMatchSt : MatchesChipFull gb10 st.regs := chipMatch

theorem intCfg : UserView.CycleInterruptEntryConfig st.regs := by
  refine ⟨syncCfg.1, ?_, syncCfg.2.1, ?_⟩
  · exact gb10Feat chipMatch .FEAT_NMI false (fun i => by unfold core; split <;> rfl)
  · exact gb10Feat chipMatch .FEAT_RAS true (fun i => by unfold core; split <;> rfl)

theorem noLs64 : featureAt st.regs .FEAT_LS64 = false :=
  gb10Feat chipMatch .FEAT_LS64 false (fun i => by unfold core; split <;> rfl)

theorem ls64Out (inv : InventoryWitnesses) :
    featureAt st.regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none := by
  intro h
  exact False.elim (Bool.noConfusion (noLs64.symm.trans h))

theorem gcsEnRes0 :
    featureAt st.regs .FEAT_GCS = false →
      _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get st.regs) = 0#1 := by
  intro _
  decide +kernel

theorem ls64Dep :
    featureAt st.regs .FEAT_LS64_V = true ∨ featureAt st.regs .FEAT_LS64_ACCDATA = true →
      featureAt st.regs .FEAT_LS64 = true := by
  rintro (h | h)
  · exact False.elim (Bool.noConfusion
      ((gb10Feat chipMatch .FEAT_LS64_V false (fun i => by unfold core; split <;> rfl)).symm.trans h))
  · exact False.elim (Bool.noConfusion
      ((gb10Feat chipMatch .FEAT_LS64_ACCDATA false (fun i => by unfold core; split <;> rfl)).symm.trans h))

theorem noMteStoreOnly : featureAt st.regs .FEAT_MTE_STORE_ONLY = false :=
  gb10Feat chipMatch .FEAT_MTE_STORE_ONLY false (fun i => by unfold core; split <;> rfl)

theorem mte4PAuth2 :
    featureAt st.regs .FEAT_MTE4 = true → featureAt st.regs .FEAT_PAuth2 = true := by
  intro _
  exact gb10Feat chipMatch .FEAT_PAuth2 true (fun i => by unfold core; split <;> rfl)

theorem pmuUserOff_of_regs {s : State} (hr : s.regs = st.regs) : PerfUserAccessOff s := by
  unfold PerfUserAccessOff
  rw [hr]
  decide +kernel

theorem el3SysTrapRes0 :
    (featureAt st.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get st.regs) = 0#1) ∧
    (featureAt st.regs .FEAT_S1PIE = false → featureAt st.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get st.regs) = 0#1) :=
  ⟨fun _ => by decide +kernel, fun _ _ => by decide +kernel⟩

theorem cfgScope_of_regs {s : State} (hr : s.regs = st.regs) : CfgScope s := by
  unfold CfgScope
  rw [hr]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold enSpmAtom; decide +kernel
  · unfold pmuSwAtom; decide +kernel
  · exact gb10Feat chipMatch .FEAT_S1PIE false (fun i => by unfold core; split <;> rfl)
  · exact gb10Feat chipMatch .FEAT_S1POE false (fun i => by unfold core; split <;> rfl)
  · unfold tdccAtom; decide +kernel

theorem tlbDisabled_of_regs {s : State} (hr : s.regs = st.regs) : ModelTlbDisabled s := by
  unfold ModelTlbDisabled
  rw [hr]
  decide +kernel

theorem emulatorOff_of_regs {s : State} (hr : s.regs = st.regs) : ModelEmulatorOff s := by
  unfold ModelEmulatorOff
  rw [hr]
  decide +kernel

theorem svcHost_of_regs {s : State} (hr : s.regs = st.regs) : SvcHost s := by
  unfold SvcHost
  rw [hr]
  exact ⟨by decide +kernel, by decide +kernel⟩

end IsaWitness.Release.Export.CyclePremises
