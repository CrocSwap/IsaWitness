/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads

/-!
# `ModelIface.Step.Export.DebugOffRegs`: `Debug.Off` reads only registers (D2122 T6 (3))

`debugOff_of_regs`: a state with the registers of a `Debug.Off` state is `Debug.Off`, whatever its
memory, tags and events (the debug and profiling queries are register reads, `RegisterQuery`, as
in `CycleReads.stepReady_same_regs`). Used across the fetch's access-flag update.
This states no timing guarantee.
-/

public section
namespace IsaWitness.ModelIface.Step.DebugOffRegs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Exception.Drive (Same)
open IsaWitness.Std.UserView.CycleReads (answers_same_regs sp_keep br_keep)
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `Debug.Off` holds at any state with the registers of a `Debug.Off` state. -/
theorem debugOff_of_regs {s t : State} (regs : t.regs = s.regs) (h : Debug.Off s) :
    Debug.Off t := by
  obtain ⟨word, readWord, hde, tda, status⟩ := h.noHalt.edscr
  obtain ⟨u, before, _⟩ := readWord s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have readWordT : Debug.Answers (EDSCR_read ()) t word := by
    rw [← decoded, ← regs]
    exact Debug.edscr_answers _
  refine ⟨?_, ⟨⟨word, readWordT, hde, tda, status⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [regs] using h.mdscr
  · have origin : Same s s := ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨u, raw, _⟩ := Debug.edeccr_answers s s origin
    obtain ⟨v, zero, _⟩ := h.noHalt.edeccr s origin
    have sameValue := (EStateM.Result.ok.inj (raw.symm.trans zero)).1
    rw [← sameValue, ← regs]
    exact Debug.edeccr_answers _
  · simpa only [regs] using h.noHalt.edecr
  · exact answers_same_regs
      (IsaWitness.Std.UserView.CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled _)
      (sp_keep ()) regs h.speOff
  · simpa only [regs] using h.speIdle
  · rw [regs]
    exact answers_same_regs
      (IsaWitness.Std.UserView.CycleReads.QueryAuto.ArmFull.Functions.BranchRecordAllowed _)
        (br_keep _) regs h.brbeOff

end IsaWitness.ModelIface.Step.DebugOffRegs
