/-
af2 (pipeline lane), decision 128. The EL3 PAC trap through the EL3 trap gap, in the pattern of `WfxEl3Trap`
(S3WaitHint) / `wfxEl3Trap_of_el3TrapsAt` (S3El3RouteDischarge): at EL0 with `SCR_EL3.API = 0`, `TrapPACUse EL3`
hands off (`pacTrap_handoff`, UserView/Decode/Forms/Internal/PacEntry.lean) to
`AArch64_TakeException EL3 rec pc 0` with a `PACTrap` record, `pavalid = false`. That call is an `EL3RouteTrap`
(`takeException` clause, `EL3PacTrap` disjunct, ct1-pacEl3-edit.diff), so `EL3TrapsAt` ends it in `ExcTakenDone`.
Requires the S3TakenQ edit of ct1-pacEl3-edit.diff (`EL3PacTrap`, the widened `EL3RouteTrap`).
-/
module
public import IsaWitness.Std.Cycle.Proof.S3El3RouteDischarge
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacEntry
import all IsaWitness.Std.Cycle.Proof.S3El3RouteDischarge
import all IsaWitness.Std.Cycle.Proof.S3WaitHint
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000

public section

/-- The EL3 PAC trap premise (shape of `WfxEl3Trap`): from every strong state with EL3 implemented and
`SCR_EL3.API = 0`, `TrapPACUse EL3` ends in a taken entry. -/
def PacEl3Trap (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  ∀ t : IsaWitness.Std.State, ExecInvW W sX t → SimdAccess.hasEL3 t.regs = true →
    _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1 →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (TrapPACUse EL3 t)

/-- `PacEl3Trap` from the EL3 trap gap (decision 128; the EL3 branch of `wfxEl3Trap_of_el3TrapsAt`). `hW` / `ha64`
are kept for the uniform signature of the `*_of_el3TrapsAt` family (the PAC trap has no EL2 redirect). -/
theorem pacEl3Trap_of_el3TrapsAt {W : Footprint} (_hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (_ha64 : sX.regs.PSTATE.nRW = 0#1) (hT : EL3TrapsAt W sX) : PacEl3Trap W sX := by
  unfold EL3TrapsAt at hT
  intro t ht h3 hapi
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 ht).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hav : haveEL t.regs EL3 = true := (SimdAccess.haveEL3_eq t.regs cfg.noAArch32Above).trans h3
  obtain ⟨action, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hEq⟩ :=
    pacTrap_handoff EL3 t cfg.el0 (by decide) hav
  rw [hEq]
  have hKindLive : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact Or.inl (by simp [EntryReportKind])
  have hNoFarC : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
    rw [hKind]; rfl
  have hNoFar : Exception.reportsFar rec.exceptype = false := by
    rw [hKind]; rfl
  have hIb : ExecInvW W sX before := execInvW_of_same ht same.1 same.2.1 same.2.2.1
  exact hT before (.takeException EL3 rec t.regs._PC 0) hIb
    (Or.inr ⟨rfl, Or.inr ⟨hKind, by rw [same.1]; exact h3, by rw [same.1]; exact hapi⟩,
      Or.inl hKindLive, hNoPa, hNoFar, hNoFarC⟩)

/-- Satisfiability of `pacEl3Trap_of_el3TrapsAt`'s hypotheses: `s3_el3RouteDischarge_sat`'s witness
(`W = []`, default state) satisfies `WriteFpOK`, `nRW = 0` and `EL3TrapsAt`. -/
theorem s3_pacEl3_sat :
    ∃ (W : Footprint) (sX : IsaWitness.Std.State),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ EL3TrapsAt W sX ∧ PacEl3Trap W sX := by
  obtain ⟨W, sX, hW, ha64, hT, _, _⟩ := s3_el3RouteDischarge_sat
  exact ⟨W, sX, hW, ha64, hT, pacEl3Trap_of_el3TrapsAt hW ha64 hT⟩

end

end IsaWitness.Std.Cycle.Proof
