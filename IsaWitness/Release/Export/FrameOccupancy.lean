/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FetchOccupancy
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Release.InstructionOccupancy
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 12000

theorem fetchViewInput : ∃ s f x c acc drawn w, FetchHyp s c acc ∧ ReachExec s f x drawn w := by
  obtain ⟨s, f, x, c, acc, d, w, h, _, r, _⟩ := fetchReached
  exact ⟨s, f, x, c, acc, d, w, h, r⟩

theorem sameExecPair : ∃ s f g x y a b w, ReachExec s f x a w ∧ ReachExec s g y b w := by
  obtain ⟨s, f, x, _, _, d, w, _, r⟩ := fetchViewInput
  exact ⟨s, f, f, x, x, d, d, w, r, r⟩

theorem sveFetchFrameInput : ∃ s f x c acc drawn w, FetchHyp s c acc ∧ ReachExec s f x drawn w ∧
    Mem.Store.MemPremises s := by
  obtain ⟨s, f, x, c, acc, d, w, h, _, r, m⟩ := fetchReached
  exact ⟨s, f, x, c, acc, d, w, h, r, m⟩

theorem retireBanksInput : IsaWitness.ModelIface.Step.StepFacts ∧
    ∃ t u final, CycleExecReady t ∧ retireEvent t = .ok () u ∧ userEnd u = .ok () final := by
  obtain ⟨u, t, h⟩ := retired
  exact ⟨stepSupplier, st, u, t, entry.1, h⟩

theorem sveWalkFrameInput : ∃ s u see, DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧
    ExecInvW [] s s ∧ u.regs = Register.SEE.set see s.regs ∧ u.mem = s.mem ∧ CycleExecReady u :=
  ⟨st, st, Register.SEE.get st.regs, dataBacked, premises,
    ⟨⟨entry, fun k _ => LocAlg.copy_self k st.regs⟩, rfl⟩,
    (LocAlg.copy_self (.bInt .SEE) st.regs).symm, rfl, entry.1⟩

end IsaWitness.Release.InstructionOccupancy
