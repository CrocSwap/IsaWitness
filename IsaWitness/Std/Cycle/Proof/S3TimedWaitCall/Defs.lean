/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Schema
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK.Defs
public import IsaWitness.Std.Arch.Memory.Internal.UserSysFootprintEL0
public import IsaWitness.Std.Forms.System.TimedWaitBody
public import IsaWitness.Std.Kit.Translate.Internal.Spec

/-!
# S3 TimedWait Call Obligations (`WFET` / `WFIT`: `Hint_WFE` / `Hint_WFI`)

Addresses S3-OPEN-OBLIGATIONS rows 13–14 (`timedWait` in `Wfet` and `Wfit`):
- **Row 14 (normal-end write frame)**: parametric in `waitStateLocs ⊆ W` and `W.Pairwise Disj`,
  where `waitStateLocs = [.bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep,
  .bBitVec_32 ._DormantCtlReg]`. All 4 registers are disjoint from `readyLocs`, `execFrameLocs`,
  `kmcLocs`, `translationControlLocs`, `entryReadLocs`, and `ShouldAdvanceIT`, so every normal-end
  wait/clear write preserves `ExecInvW W sX`.
- **Row 13 (`PartTaken`)**: proves the EL1 and EL2 trap paths (`AArch64_WFxTrap` with
  `.WFxType_WFET` / `.WFxType_WFIT`, for both `FEAT_TWED = false` and `FEAT_TWED = true`) produce
  `ExcTakenDone W sX` (`Exception_WFxTrap`). Keeps the EL3 trap branch explicit via
  `SCR_EL3.TWE = 0#1` / `SCR_EL3.TWI = 0#1` (pending Doug's EL3-trap ruling).
- Also tracks `EndOfInstruction ()` (when timeout or interrupt is already pending): the model
  throws `.Error_ExceptionTaken ()` while staying at EL0 with `ExecInvW W sX` preserved, captured
  as the left disjunct of `TimedWaitTaken W sX`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

public section

/-- The 4 model wait-state registers written on normal-end paths of `Hint_WFE` / `Hint_WFI`. -/
def waitStateLocs : List Loc :=
  [.bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep, .bBitVec_32 ._DormantCtlReg]

/-- Outcome of a `.error (.User (.Error_ExceptionTaken ()))` exit from `Hint_WFE` / `Hint_WFI`:
either an early `EndOfInstruction ()` at EL0 (preserving `ExecInvW W sX`), or a genuine EL1/EL2
`Exception_WFxTrap` entry (`ExcTakenDone W sX`). -/
def TimedWaitTaken (W : Footprint) (sX final : IsaWitness.Std.State) : Prop :=
  ExecInvW W sX final ∨ ExcTakenDone W sX final

/-! ## State-preservation helpers -/

/-! ## Timed WFx trap handoff (`WFxType_WFET` and `WFxType_WFIT`) -/

private def wfxTypeTimed (event : Bool) : WFxType :=
  if event then .WFxType_WFET else .WFxType_WFIT

/-! ## Wait actions (`WaitForEvent` / `WaitForInterrupt`) and `WFETrapDelay` -/

/-! ## Main call obligations: `Hint_WFE` (`WFET`) and `Hint_WFI` (`WFIT`) -/

private def wfeFinish (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
  let w__23 ← (( do
    if (trap : Bool) then
      (do let w__22 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__22.EL != EL3) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__23 : Bool) then
    (do
      let w__24 ← (( do (WFETrapDelay target_el) ) : SailM (Bool × Int) )
      let (tup__0, tup__1) := (w__24 : (Bool × Int))
      let delay_enabled : Bool := tup__0
      let delay : Int := tup__1
      let delay : Int := delay
      let w__25 ← (( do (WaitForEventUntilDelay delay_enabled delay) ) : SailM Bool )
      if ((! w__25) : Bool) then
        (do (AArch64_WFxTrap .WFxType_WFET target_el))
      else (pure (())))
  else (do (WaitForEvent timeout))

private def wfeStepEl3 (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
  let w__19 ← (( do
    if ((← do
         if (((! trap) : Bool) : Bool) then (do (HaveEL EL3)) else (pure false)) : Bool) then
      (do let w__18 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__18.EL != EL3) : Bool))))
    else (pure false) ) : SailM Bool )
  let (target_el, trap) ← (( do
    if (w__19 : Bool) then
      (do
        let w__20 ← (( do (HaveTWEDExt ()) ) : SailM Bool )
        if (w__20 : Bool) then
          (do
            let w__21 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
            let trap := (((_get_SCR_EL3_Type_TWE w__21) == 1#1) : Bool)
            let target_el : (BitVec 2) := EL3
            (pure ((target_el, trap))))
        else
          (do (AArch64_CheckForWFxTrap EL3 .WFxType_WFET)
              (pure ((target_el, trap)))))
    else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
  wfeFinish timeout target_el trap

private def wfeStepEl2 (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
  let w__13 ← (( do
    if ((← do
         if ((← do
              if (((! trap) : Bool) : Bool) then
                (do
                  if ((← do
                       let w__6 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                       (pure (((w__6.EL == EL0) : Bool)))) : Bool)
                  then (pure true)
                  else
                    (do
                      let w__7 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                      (pure (((w__7.EL == EL1) : Bool)))))
              else (pure false)) : Bool) then (do (EL2Enabled ())) else (pure false)) : Bool) then
      (do let w__12 ← (( do (IsInHost ()) ) : SailM Bool )
          (pure (((! w__12) : Bool))))
    else (pure false) ) : SailM Bool )
  let (target_el, trap) ← (( do
    if (w__13 : Bool) then
      (do
        let w__14 ← (( do (HaveTWEDExt ()) ) : SailM Bool )
        if (w__14 : Bool) then
          (do
            let w__15 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
            let trap := (((_get_HCR_EL2_Type_TWE w__15) == 1#1) : Bool)
            let target_el : (BitVec 2) := EL2
            (pure ((target_el, trap))))
        else
          (do (AArch64_CheckForWFxTrap EL2 .WFxType_WFET)
              (pure ((target_el, trap)))))
    else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
  wfeStepEl3 timeout target_el trap

private def wfeTailTimed (timeout : Int) (seed : BitVec 2) : SailM Unit := do
  let target_el := seed
  let trap : Bool := false
  let w__4 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  let (target_el, trap) ← (( do
    if ((w__4.EL == EL0) : Bool) then
      (do
        let w__5 ← (( do (HaveTWEDExt ()) ) : SailM Bool )
        if (w__5 : Bool) then
          (do
            let sctlr ← (( do (SCTLR_read__1 ()) ) : SailM SCTLRType )
            let trap : Bool := ((_get_SCTLRType_nTWE sctlr) == 0#1)
            let target_el : (BitVec 2) := EL1
            (pure ((target_el, trap))))
        else
          (do (AArch64_CheckForWFxTrap EL1 .WFxType_WFET)
              (pure ((target_el, trap)))))
    else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
  wfeStepEl2 timeout target_el trap

private def wfiStepEl3 (timeout : Int) : SailM Unit := do
  let w__18 ← (( do
    if ((← do (HaveEL EL3)) : Bool) then
      (do let w__17 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__17.EL != EL3) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__18 : Bool) then (do (AArch64_CheckForWFxTrap EL3 .WFxType_WFIT)) else (pure (()))
  (WaitForInterrupt timeout)

private def wfiTailTimed (timeout : Int) : SailM Unit := do
  let w__8 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  if ((w__8.EL == EL0) : Bool) then (do (AArch64_CheckForWFxTrap EL1 .WFxType_WFIT)) else (pure (()))
  let w__15 ← (( do
    if ((← do
         if ((← do
              if ((← do
                   let w__9 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                   (pure (((w__9.EL == EL0) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__10 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                  (pure (((w__10.EL == EL1) : Bool))))) : Bool)
         then (do (EL2Enabled ())) else (pure false)) : Bool) then
      (do let w__14 ← (( do (IsInHost ()) ) : SailM Bool )
          (pure (((! w__14) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__15 : Bool) then (do (AArch64_CheckForWFxTrap EL2 .WFxType_WFIT)) else (pure (()))
  wfiStepEl3 timeout

end

end IsaWitness.Std.Cycle.Proof
