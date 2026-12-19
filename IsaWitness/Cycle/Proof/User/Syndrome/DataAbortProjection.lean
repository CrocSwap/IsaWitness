/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `DataAbortProjection` — read/write success & abort `RunOK2` lifts -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Lift a `Mem_read` success-or-data-abort frame into `RunOK2` at `ExecInvP I sX`. -/
theorem memRead_projection_of_frame {I : State → Prop} {sX u : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (h : ExecInvP I sX u)
    (hFrame : (∃ v z, Mem_read va n acc u = .ok v z ∧ z.regs = u.regs ∧ (I u → I z)) ∨
      (∃ z, Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) z ∧
        CycleEpilogueReady z ∧ projRegs z = projRegs u)) :
    RunOK2 (ExecInvP I sX) (fun t => projRegs t = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((Call.mem (.read va n acc)).run u) := by
  simp only [Call.run, Mem.Call.run]
  rcases hFrame with ⟨v, z, hok, hr, hI⟩ | ⟨z, herr, hep, hpr⟩
  · exact runOK2P_of_same h hok hr hI
  · exact runOK2P_of_taken herr fun _ => ⟨hep, hpr.trans h.2⟩

/-- Lift a `Mem_write` success-or-data-abort frame into `RunOK2` at `ExecInvP I sX`. -/
theorem memWrite_projection_of_frame {I : State → Prop} {sX u : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {val : BitVec (n * 8)}
    (h : ExecInvP I sX u)
    (hFrame : (∃ z, (Call.mem (.write va n acc val)).run u = .ok () z ∧
        z.regs = u.regs ∧ (I u → I z)) ∨
      (∃ z, (Call.mem (.write va n acc val)).run u =
        .error (.User (.Error_ExceptionTaken ())) z ∧
        CycleEpilogueReady z ∧ projRegs z = projRegs u)) :
    RunOK2 (ExecInvP I sX) (fun t => projRegs t = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((Call.mem (.write va n acc val)).run u) := by
  rcases hFrame with ⟨z, hok, hr, hI⟩ | ⟨z, herr, hep, hpr⟩
  · exact runOK2P_of_same h hok hr hI
  · exact runOK2P_of_taken herr fun _ => ⟨hep, hpr.trans h.2⟩

/-- Successful `Mem_read` preserving `regs` preserves `projRegs` (`ReadSuccessAgreement`). -/
theorem memRead_ok_projRegs {I : State → Prop} {sX u z : State} (h : ExecInvP I sX u)
    (hr : z.regs = u.regs) : projRegs z = projRegs sX :=
  projRegs_of_same hr h

/-- Successful `Mem_write` preserving `regs` preserves `projRegs` (`WriteSuccessAgreement`). -/
theorem memWrite_ok_projRegs {I : State → Prop} {sX u z : State} (h : ExecInvP I sX u)
    (hr : z.regs = u.regs) : projRegs z = projRegs sX :=
  projRegs_of_same hr h

end IsaWitness.Cycle.Proof.User.Syndrome
