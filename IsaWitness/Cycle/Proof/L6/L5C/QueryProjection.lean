/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2.ErrorQuiet
public import IsaWitness.Cycle.Interface.L6Boundary

@[expose] public noncomputable section

/-! # L6 Lane L5C (`M3` A40): `QueryProjection` — `ExecInvP` and `RunOK2` projection lemmas -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.L6.L2

namespace IsaWitness.Cycle.Proof.L6.L5C
set_option autoImplicit false

/-- Execution invariant `I` strengthened with projected user-register equality to `sX`. -/
def ExecInvP (I : State → Prop) (sX u : State) : Prop :=
  I u ∧ projRegs u = projRegs sX

theorem projRegs_of_execInvP {I : State → Prop} {sX u : State} (h : ExecInvP I sX u) :
    projRegs u = projRegs sX := h.2

/-- `ExecInvP` is kept by any step preserving `I` and `regs`. -/
theorem execInvP_same {I : State → Prop} {sX s t : State}
    (hr : t.regs = s.regs) (hI : I s → I t)
    (h : ExecInvP I sX s) : ExecInvP I sX t := by
  refine ⟨hI h.1, ?_⟩
  have hp : projRegs t = projRegs s := by unfold projRegs; rw [hr]
  exact hp.trans h.2

/-- The start projection is kept by any step preserving `regs`. -/
theorem projRegs_of_same {I : State → Prop} {sX s t : State}
    (hr : t.regs = s.regs) (h : ExecInvP I sX s) : projRegs t = projRegs sX := by
  have hp : projRegs t = projRegs s := by unfold projRegs; rw [hr]
  exact hp.trans h.2

/-- Normal end preserving `I` and `regs`. -/
theorem runOK2P_of_same {α : Type} {I Iw E : State → Prop} {sX s t : State}
    {x : SailM α} {v : α} (hs : ExecInvP I sX s) (h : x s = .ok v t)
    (hr : t.regs = s.regs) (hI : I s → I t) :
    RunOK2 (ExecInvP I sX) Iw E (x s) := by
  rw [h]
  exact execInvP_same hr hI hs

/-- Untaken allowed user exception with unchanged `regs`. -/
theorem runOK2P_of_untaken {α : Type} {I Is E : State → Prop} {sX s t : State}
    {x : SailM α} {e : exception} (hs : ExecInvP I sX s) (h : x s = .error (.User e) t)
    (hall : AllowedExc e) (hnt : ¬ IsExceptionTaken e) (hr : t.regs = s.regs) :
    RunOK2 Is (fun u => projRegs u = projRegs sX) E (x s) := by
  rw [h]
  refine ⟨hall, ?_⟩
  simp only [hnt, ite_false]
  exact projRegs_of_same hr hs

/-- Taken exception satisfying `E` at the entry state `t`. -/
theorem runOK2P_of_taken {α : Type} {Is Iw E : State → Prop} {s t : State} {x : SailM α}
    (h : x s = .error (.User (.Error_ExceptionTaken ())) t) (hE : E t) :
    RunOK2 Is Iw E (x s) := by
  rw [h]
  refine ⟨?_, ?_⟩
  · unfold AllowedExc; simp [IsExceptionTaken]
  · simp only [IsExceptionTaken, ite_true]; exact hE

end IsaWitness.Cycle.Proof.L6.L5C
