/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Trap

public section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions Exception
set_option autoImplicit false

theorem abortEntry {va : BitVec 64} {a : AccessDescriptor} {r : Regs} {z : State}
    (trace : SveAbortTrace va a r z) :
    (z.regs.PSTATE.EL = EL1 ∨ z.regs.PSTATE.EL = EL2) ∧
    ∃ (before : State) (rec : ExceptionRecord), before.regs = r ∧
      Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec r._PC 0 before z := by
  obtain ⟨_, _, hook, recorded, rec, el, _, _, _, _, same, log, _, levels, _, level, receipt⟩ :=
    trace
  have regs : recorded.regs = hook.regs := by cases log; rfl
  rw [level]
  exact ⟨levels, recorded, rec, regs.trans same, receipt⟩

theorem trapEntry {r : Regs} {z : State}
    (trap : SveGateReceipt r z ∨ ∃ va a, SveAbortTrace va a r z) :
    ∃ (before : State) (rec : ExceptionRecord), before.regs = r ∧
      Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec r._PC 0 before z := by
  rcases trap with (access | branch) | ⟨_, _, trace⟩
  · obtain ⟨_, rec, before, same, _, _, _, level, _, receipt⟩ := access
    rw [level]
    exact ⟨before, rec, same, receipt⟩
  · obtain ⟨el, rec, before, same, _, _, receipt⟩ := branch
    have level : z.regs.PSTATE.EL = el := by
      obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
      simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
    rw [level]
    exact ⟨before, rec, same, receipt⟩
  · exact (abortEntry trace).2

end IsaWitness.Std.SveV1
