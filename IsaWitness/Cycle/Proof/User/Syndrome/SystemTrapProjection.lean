/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection

@[expose] public noncomputable section

/-! # L5C (`M3` A40): `SystemTrapProjection` — sys-access, atomic, monitor `RunOK2` lifts -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- EL0 system access trap preserves `CycleEpilogueReady` and `projRegs`
(`SystemTrapProjection` / `SysAccessProjection`). -/
theorem sysAccessTrap_projection_of_entry {α : Type} {I Is Iw : State → Prop} {sX s : State}
    {c : Call α} (h : ExecInvP I sX s)
    (htaken : ∃ t, (c.run : SailM α) s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((c.run : SailM α) s) := by
  obtain ⟨t, hrun, hep, hpr⟩ := htaken
  exact runOK2P_of_taken hrun fun _ => ⟨hep, hpr.trans h.2⟩

/-- Atomic/monitor call lifter (`AtomicProjection` / `MonitorProjection`): either succeeds
preserving `regs` and `I`, or enters an exception preserving `CycleEpilogueReady` and
`projRegs`. -/
theorem atomicMonitor_projection_of_frame {α : Type} {I : State → Prop} {sX u : State}
    {c : Call α} (h : ExecInvP I sX u)
    (hFrame : (∃ v z, (c.run : SailM α) u = .ok v z ∧ z.regs = u.regs ∧ (I u → I z)) ∨
      (∃ z, (c.run : SailM α) u = .error (.User (.Error_ExceptionTaken ())) z ∧
        CycleEpilogueReady z ∧ projRegs z = projRegs u)) :
    RunOK2 (ExecInvP I sX) (fun t => projRegs t = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((c.run : SailM α) u) := by
  rcases hFrame with ⟨v, z, hok, hr, hI⟩ | ⟨z, herr, hep, hpr⟩
  · exact runOK2P_of_same h hok hr hI
  · exact runOK2P_of_taken herr fun _ => ⟨hep, hpr.trans h.2⟩

end IsaWitness.Cycle.Proof.User.Syndrome
