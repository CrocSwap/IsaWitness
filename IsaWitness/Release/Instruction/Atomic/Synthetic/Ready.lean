/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Entry
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Backed
public import IsaWitness.Cycle.Interface.SveV1.C
public import IsaWitness.Chip.Interface.Discharge
import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.ModelIface.Step.Export.SveV1.C
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SveV1 IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
attribute [local instance] stepSupplier

theorem chipMatch : MatchesChipFull gb10 st.regs := by
  obtain ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩ := UpperWitness.matched
  exact ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩

theorem ready : UserReadyCycle st := by
  have h : DebugResourcesWellFormed st.regs ∧ PmuCountersWellFormed st.regs ∧
      PAMaxWellFormed st.regs ∧ ZeroBlockWellFormed st.regs ∧ BrbeRecordsWellFormed st.regs ∧
      RmeDependencies st.regs ∧ Res0WalkWellFormed st.regs ∧ GptConfigWellFormed st.regs ∧
      RealmEL2 st.regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ⟨a,b,c,d,e,f,g,mair,i,j⟩, ?_, .inl ?_,
    ⟨software, off, ?_, entry.1.1.cycle⟩⟩
  · decide +kernel
  · decide +kernel
  · unfold ImplementationParametersWellFormed ValidImplementedVectorLength
    decide +kernel
  · unfold SecurityEncodingValid
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Exception.CatchQuiet
    decide +kernel

theorem premises : Mem.Store.MemPremises st :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem retired : ∃ u t, retireEvent st = .ok () u ∧ userEnd u = .ok () t := by
  obtain ⟨u, t, h, k, _⟩ := finishRetired entry.1
  exact ⟨u, t, h, k⟩

end IsaWitness.Release.Instruction.Atomic.Synthetic
