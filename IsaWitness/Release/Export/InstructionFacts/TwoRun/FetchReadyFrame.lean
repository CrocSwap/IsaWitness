/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.FetchReadyFrame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedFetch
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.FetchReadyFrame
open ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun (FetchReady)
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Std.SveV1 (stepSupplier)
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] stepSupplier

export _root_.IsaWitness.Release.TwoRun
  (debugOff_seeSet' debugOff_writeX64' fetchReady_seeSet)

theorem see : ∃ (s : State) (_ : Int), Debug.Off s :=
  ⟨st, 1, off⟩

theorem write : ∃ (s : State) (_ : BitVec 5) (_ : BitVec 64), Debug.Off s :=
  ⟨st, 1, 42, off⟩

theorem frame : ∃ (pubMem : Nat → Prop) (s : State) (_ : Int), FetchReady pubMem s :=
  ⟨_, st, 1, pairedReady⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.FetchReadyFrame
