/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.AtomicMappedRun

public section
namespace IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic
open IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.Release.Instruction.Atomic
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Release.Instruction.Atomic (mappedCasScope)
export _root_.IsaWitness.Release.Instruction.Atomic (mappedCasLeaf mapped_chunks)

theorem casAlternative :
    ∃ alt, alt ∈ (translate config (memOf start) (accessOf mappedCas true) 0#64).alts := by
  rw [start_mem]
  have h : (translate config (fun x => (lookup x).getD 0) (accessOf mappedCas true)
      0#64).alts ≠ [] := by decide +kernel
  exact List.exists_mem_of_ne_nil _ h

end IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic
