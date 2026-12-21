/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3TimedWait
public import IsaWitness.ModelIface.Step.Shims

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3TimedWait
namespace IsaWitness.ModelIface.Step.S3TimedWait
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable [IsaWitness.ModelIface.Step.StepFacts]
def wfxTypeTimed (event : Bool) : WFxType :=
  if event then .WFxType_WFET else .WFxType_WFIT

def wfxTrapControl (event : Bool) (el : BitVec 2) (r : Regs) : Bool :=
  if el = EL1 then
    (if event then _get_SCTLRType_nTWE (LdstKit.sctlr0 r) else
      _get_SCTLRType_nTWI (LdstKit.sctlr0 r)) == 0#1
  else if el = EL2 then
    (if event then _get_HCR_EL2_Type_TWE (Register.HCR_EL2.get r) else
      _get_HCR_EL2_Type_TWI (Register.HCR_EL2.get r)) == 1#1
  else
    (if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get r) else
      _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get r)) == 1#1

def wfxTrapCheckState (el : BitVec 2) (s : State) : State :=
  let t := bumpState 727 s
  if el = EL1 then bumpState 667 (skipState (LdstKit.regime0Sites s.regs) t) else t

def wfeFinish (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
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

def wfeStepEl3 (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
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

def wfeStepEl2 (timeout : Int) (target_el : BitVec 2) (trap : Bool) : SailM Unit := do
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

def wfeTailTimed (timeout : Int) (seed : BitVec 2) : SailM Unit := do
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

def wfiStepEl3 (timeout : Int) : SailM Unit := do
  let w__18 ← (( do
    if ((← do (HaveEL EL3)) : Bool) then
      (do let w__17 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__17.EL != EL3) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__18 : Bool) then (do (AArch64_CheckForWFxTrap EL3 .WFxType_WFIT)) else (pure (()))
  (WaitForInterrupt timeout)

def wfiTailTimed (timeout : Int) : SailM Unit := do
  let w__8 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  if ((w__8.EL == EL0) : Bool) then
    (do (AArch64_CheckForWFxTrap EL1 .WFxType_WFIT))
  else (pure (()))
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
  if (w__15 : Bool) then
    (do (AArch64_CheckForWFxTrap EL2 .WFxType_WFIT))
  else (pure (()))
  wfiStepEl3 timeout

def WfxEl12Trace (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ {u mid tE : State} {el : BitVec 2} {rec : ExceptionRecord},
    ExecInvW W sX u →
    rec.exceptype = .Exception_WFxTrap →
    mid.regs = u.regs → mid.mem = u.mem → mid.tags = u.tags →
    (el = 1#2 ∨ el = 2#2) →
    tE.regs.PSTATE.EL = el →
    (el = EL2 → SimdAccess.el2At u.regs = true) →
    Receipt entrySub el rec u.regs._PC 0 mid tE →
    tE.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR →
    rec.pavalid = false →
    AArch64_TakeException el rec u.regs._PC 0 mid = .error (.User (.Error_ExceptionTaken ())) tE →
    E tE

end IsaWitness.ModelIface.Step.S3TimedWait
