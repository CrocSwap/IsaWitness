/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.EntryEvents

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.UserView Exception UserView.LocAlg
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem restoreSpeL (fp : Footprint) (s t : Regs)
    (away : Loc.bBool .SPESampleInFlight ∉ fp) :
    Register.SPESampleInFlight.get (fp.restore s t) =
      Register.SPESampleInFlight.get t := by
  induction fp generalizing t with
  | nil => rfl
  | cons loc rest ih =>
    simp only [List.mem_cons, not_or] at away
    rw [Exception.restore_cons, ih _ away.2]
    cases loc with
    | field name => cases name <;> rfl
    | bBool k =>
      have ne : Bank_Bool.SPESampleInFlight ≠ k := fun e => away.1 (congrArg _ e)
      simp [Loc.copy, Register.SPESampleInFlight, Regs.ref_Bool, ne]
    | _ => rfl

theorem entrySpeL {el : BitVec 2} {s t : State} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} (nz : el ≠ EL0)
    (receipt : Iesb.Receipt Iesb.entrySub el rec ret off s t) :
    Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs ∧
    t.regs.PSTATE.EL = el := by
  obtain ⟨q, _, _, _, _, ps, _, _, frame, _⟩ := receipt
  have levels : el = EL1 ∨ el = EL2 ∨ el = EL3 := by
    exact (by decide : ∀ e : BitVec 2, e ≠ EL0 → e = EL1 ∨ e = EL2 ∨ e = EL3) el nz
  have h := restoreSpeL
    (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe))
    s.regs t.regs (by rcases levels with rfl | rfl | rfl <;> decide)
  rw [frame] at h
  exact ⟨h.symm, by simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]⟩

end IsaWitness.Std.SveV1
