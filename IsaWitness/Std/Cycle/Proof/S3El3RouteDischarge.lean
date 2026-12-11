/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3WaitHint
public import IsaWitness.Std.Cycle.Proof.S3UserSysFp
import all IsaWitness.Std.Cycle.Proof.S3WaitHint
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3UserSysFp
import all IsaWitness.Std.Cycle.Proof.S3El3Traps
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.HintWaitOutcome
public import IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxTrapEntry
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxWait
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxInterrupt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.HintWaitOutcome
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Kit.LoadStore.Align
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Base.Draw

/-!
# S3: the userSys / hint EL3 trap premises from `EL3TrapsAt`

`FpEl3Trap` (EL0 FP gate's EL3 branch, `S3UserSysFp`) and `WfxEl3Trap` (plain `WFE`/`WFI` trap to EL3,
`S3WaitHint`) both follow from the EL3 trap gap `EL3TrapsAt W sX` (`S3PartTaken`):

* `fpEl3Trap_of_el3TrapsAt`: `AArch64_SystemAccessTrap 3 7` is `(Call.exc (.systemAccessTrap 3#2 7)).run`, and
  `fpTrap3` is exactly `EL3RouteTrap`'s FP clause.
* `wfxEl3Trap_of_el3TrapsAt`: `AArch64_WFxTrap _ EL3` builds a WFx record and hands off to
  `AArch64_TakeException el rec ret 0` with `el = EL3` (an `EL3RouteTrap` / `EL3WfxTrap` call) or, on the
  `HCR_EL2.TGE` redirect, `el = EL2`, an ordinary EL2 entry ending in `ExcTakenDone`.
* `s3_el3RouteDischarge_sat`: the full hypothesis set, with `W = []` and a register file without EL3.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

public section

private theorem runOK2_is_weaken {α : Type} {W : Footprint} {sX : IsaWitness.Std.State}
    {Iw E : IsaWitness.Std.State → Prop} {r : EStateM.Result (Sail.Error exception) IsaWitness.Std.State α}
    (h : RunOK2 (ExecInvW W sX) Iw E r) : RunOK2 (ExecW sX) Iw E r := by
  cases r with
  | ok a t => exact (h : ExecInvW W sX t).1.1
  | error e t => cases e <;> exact h

/-- `FpEl3Trap` from the EL3 trap gap. -/
theorem fpEl3Trap_of_el3TrapsAt {W : Footprint} {sX : IsaWitness.Std.State} (hT : EL3TrapsAt W sX) :
    FpEl3Trap W sX := fun u hu h3 => by
  unfold EL3TrapsAt at hT
  exact runOK2_is_weaken (hT u (.systemAccessTrap 3#2 7) hu (Or.inr ⟨rfl, rfl, h3⟩))

/-- `WfxEl3Trap` from the EL3 trap gap. -/
theorem wfxEl3Trap_of_el3TrapsAt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hT : EL3TrapsAt W sX) : WfxEl3Trap W sX := by
  unfold EL3TrapsAt at hT
  intro event t ht h3 htw
  obtain ⟨hExec, ⟨hSync, hA64Enc⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 ht).1).1
  have cfg := execConfig_of_ready hExec hSync
  obtain ⟨action, before, ⟨rec, el, hAllowed, hKind, _, hNoPa, rfl⟩, same, hEq⟩ :=
    wfxTrapTimed_handoffP event EL3 t cfg (by decide)
  change RunOK2 _ _ _ (AArch64_WFxTrap (wfxTypePlain event) EL3 t)
  rw [hEq]
  have hKindLive : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact Or.inl (by simp [EntryReportKind])
  have hNoFarC : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
    rw [hKind]; rfl
  have hNoFar : Exception.reportsFar rec.exceptype = false := by
    rw [hKind]; rfl
  rcases hAllowed with ⟨rfl, hen⟩ | rfl
  · -- `HCR_EL2.TGE` redirect: an ordinary EL2 entry.
    have hEncNe : t.regs.__ThisInstrEnc ≠ .__T16 := by
      rw [thisInstrA64_iff.1 hA64Enc]; intro h; cases h
    obtain ⟨final, hTake, hEp, hRec, _, hEdscr⟩ :=
      taken_of_handoff_edscr t before EL2 rec t.regs._PC 0 hExec hSync hEncNe same (.inr rfl)
        (fun _ => el2Enabled_of_el2At hExec.1.user hen) hKindLive hNoPa hNoFarC
    rw [hTake]
    exact (runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken],
        by simpa [IsExceptionTaken] using
          excTakenDone_of_receipt hW ha64 ht (.inr rfl) hEp hNoFar hRec hEdscr⟩
  · -- the EL3 entry: an `EL3RouteTrap` call.
    have hIb : ExecInvW W sX before := execInvW_of_same ht same.1 same.2.1 same.2.2.1
    have hTwx : _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get before.regs) = 1#1 ∨
        _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get before.regs) = 1#1 := by
      rw [same.1]
      cases event
      · exact Or.inr htw
      · exact Or.inl htw
    exact hT before (.takeException EL3 rec t.regs._PC 0) hIb
      (Or.inr ⟨rfl, Or.inl ⟨hKind, by rw [same.1]; exact h3, hTwx⟩, Or.inl hKindLive, hNoPa, hNoFar, hNoFarC⟩)

/-- Satisfiability witness for the full hypothesis sets of `fpEl3Trap_of_el3TrapsAt` and `wfxEl3Trap_of_el3TrapsAt`
(`WriteFpOK W`, `nRW = 0`, `EL3TrapsAt W sX`), with `W = []` and the default state. Every `ExecInvW` state
implements EL3; with `W = []` it has `sX`'s registers, and the default register file does not implement EL3, so no
state satisfies `ExecInvW [] default` and `EL3TrapsAt` holds. (On the pilot state `EL3TrapsAt` is not vacuous:
`CPTR_EL3` blocks SVE/SME and `SCR_EL3.EnAS0 = 0` there, so it carries the open EL3 entry itself.) -/
theorem s3_el3RouteDischarge_sat :
    ∃ (W : Footprint) (sX : IsaWitness.Std.State),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ EL3TrapsAt W sX ∧
      FpEl3Trap W sX ∧ WfxEl3Trap W sX := by
  have hW : WriteFpOK ([] : Footprint) := writeFpOK_of_strict fun el hel => by
    unfold Exception.Disj
    change (Exception.entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
      (Exception.Iesb.entrySub.spe ++ []))).Pairwise _ ∧ _
    rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have ha64 : (default : IsaWitness.Std.State).regs.PSTATE.nRW = 0#1 := by decide +kernel
  have hNo3 : hasEL3 (default : IsaWitness.Std.State).regs = false := by decide +kernel
  have hT : EL3TrapsAt [] (default : IsaWitness.Std.State) := by
    unfold EL3TrapsAt
    intro t e ht _
    have hr : t.regs = (default : IsaWitness.Std.State).regs := ht.2
    have h3 := hasEL3_of_execInvW ht
    rw [hr, hNo3] at h3
    cases h3
  exact ⟨[], default, hW, ha64, hT, fpEl3Trap_of_el3TrapsAt hT, wfxEl3Trap_of_el3TrapsAt hW ha64 hT⟩


end

end IsaWitness.Std.Cycle.Proof
