/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleAssembly
public import IsaWitness.Cycle.Export.InstrFramePhases
public import IsaWitness.Cycle.Interface.SeeReset
import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.SveV1.C
import IsaWitness.ModelIface.Step.Export.UserEndFrame
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre

public section
namespace IsaWitness.Release.Export.EntryA64
open IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleAssembly
  (exec_to_end)
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Release.Instruction.Atomic.Synthetic (st entry retired)
set_option autoImplicit false
attribute [local instance] SveV1.stepSupplier IsaWitness.Export.S6.spePostFacts

private theorem keptEncoding {x z t : State} (body : ExecW x z)
    (frame : Agree [.field .«__ThisInstrEnc»] z.regs t.regs) :
    ThisInstrA64 t.regs ∧ (seeReset t).regs.«__ThisInstrEnc» ≠ .__T16 := by
  have eq : z.regs.«__ThisInstrEnc» = t.regs.«__ThisInstrEnc» := by
    have h := congrArg Regs.«__ThisInstrEnc» (frame _ (List.mem_singleton_self _))
    exact h
  have last : t.regs.«__ThisInstrEnc» = .__A64 := eq.symm.trans body.2.1.2
  refine ⟨last, ?_⟩
  change t.regs.«__ThisInstrEnc» ≠ .__T16
  rw [last]
  intro h
  cases h

/-- The ordinary instruction arm after execution, as supplied by instrOk_phases.
The PMU event and user epilogue leave the A64 encoding in the next entry. -/
theorem afterRetire {x z u t : State} (body : ExecW x z)
    (event : (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) z = .ok () u)
    (done : userEnd u = .ok () t) :
    ThisInstrA64 t.regs ∧ (seeReset t).regs.«__ThisInstrEnc» ≠ .__T16 :=
  keptEncoding body (retire_agree body.1.1 body.1.2 body.1.1.user.el0 event done _ (by decide))

/-- For the EL0 exception arm, instrTaken_phases supplies ExecW and userEnd.
Interrupts and exceptions entering a higher level are outside this statement. -/
theorem afterEarlyEnd {x z t : State} (body : ExecW x z) (done : userEnd z = .ok () t) :
    ThisInstrA64 t.regs ∧ (seeReset t).regs.«__ThisInstrEnc» ≠ .__T16 := by
  obtain ⟨step, ns⟩ := body.1
  refine keptEncoding body (IsaWitness.ModelIface.Step.UserEndFrame.Facts.userEnd_agree z t
    step.off.speIdle (fun _ => ⟨ns.1, ns.2.1, ns.2.2, step.user.noAArch32Above,
      step.user.aa64el0, ?_, step.off.mdscr.1⟩) done _ (by decide))
  rw [step.user.el0]
  exact fun h => absurd h (by decide)

theorem retireInput : ∃ x z u t : State, ExecW x z ∧
    (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) z = .ok () u ∧ userEnd u = .ok () t := by
  obtain ⟨u, t, event, done⟩ := retired
  exact ⟨st, st, u, t, entry, event, done⟩

theorem earlyInput : ∃ x z t : State, ExecW x z ∧ userEnd z = .ok () t := by
  obtain ⟨t, done, _⟩ := SveV1.finishTaken (exec_to_end entry.1) entry.1.1.btt
  exact ⟨st, st, t, entry, done⟩

end IsaWitness.Release.Export.EntryA64
end
