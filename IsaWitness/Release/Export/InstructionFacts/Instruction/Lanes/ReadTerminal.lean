/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Release.Instruction.Atomic.AtomicMappedRunDefs
public import IsaWitness.Release.Instruction.Lanes.ReadTerminal
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Entry
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes
open IsaWitness.ModelIface
open ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Instruction.Atomic IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

export _root_.IsaWitness.Release.Instruction.Lanes (read_terminal)

theorem terminalEntry :
    ModelFacts.ForArch ∧ Step.StepFacts ∧ Arch.UserEntryVlow.Facts ∧
      Arch.UserEntryFlags.Facts ∧ Step.S3DataAbort.Facts ∧
      ∃ sX u, ExecW sX u ∧ ∃ acc : AccessDescriptor,
        (acc.acctype == .AccessType_IFETCH) = false ∧ ∃ z : State, z.regs = u.regs := by
  haveI := SveV1.stepSupplier
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    st, st, entry, mappedCas, rfl, st, rfl⟩

end IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes
