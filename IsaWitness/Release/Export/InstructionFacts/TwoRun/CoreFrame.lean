/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CoreFrame
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun
  (cfgAt_sameRegs codeAtPC_congr el0FetchPA?_congr el0ReadByte?_congr normalLeaf_congr)

theorem sameRegisters : ∃ s t : State, t.regs = s.regs :=
  ⟨start, start, rfl⟩

theorem sameTranslation : ∃ s t : State,
    (∀ va, cfgAt t va = cfgAt s va) ∧ t.mem = s.mem :=
  ⟨start, start, fun _ => rfl, rfl⟩

export _root_.IsaWitness.Release.TwoRun (cfgAt_seeSet)
export _root_.IsaWitness.Release.TwoRun (cfgAt_writeX64')
export _root_.IsaWitness.Release.TwoRun (featureAt_seeSet)
export _root_.IsaWitness.Release.TwoRun (featureAt_writeX64)
export _root_.IsaWitness.Release.TwoRun (userCtx_seeSet)
export _root_.IsaWitness.Release.TwoRun (userCtx_writeX64)
export _root_.IsaWitness.Release.TwoRun (writeX64_eq)

end IsaWitness.Release.Export.InstructionFacts.TwoRun
