/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open IsaWitness.Std.Leak IsaWitness.Std.UserView

/-- The measured VHE configuration accepts both zero and its top-byte-tagged alias.
Unrestricted write injectivity cannot be added to this mapped witness. -/
theorem release_address_alias :
    ∃ s : State, s = start ∧ el0WritePA? s 0#64 = some 0x20000 ∧
      el0WritePA? s 0x0100000000000000#64 = some 0x20000 ∧
      ¬ El0PAInjOn s (fun _ => True) := by
  have pair : el0WritePA? start 0#64 = some 0x20000 ∧
      el0WritePA? start 0x0100000000000000#64 = some 0x20000 := by
    unfold el0WritePA? el0Write?
    rw [start_mem]
    decide +kernel
  refine ⟨start, rfl, pair.1, pair.2, ?_⟩
  intro inj
  exact (by decide : (0#64) ≠ 0x0100000000000000#64)
    (inj _ _ _ trivial trivial pair.1 pair.2)

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
