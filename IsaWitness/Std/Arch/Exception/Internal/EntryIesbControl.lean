/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.Prefix
import IsaWitness.Std.Arch.Exception.Internal.PreEq

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions Register TMFailure
/-! The exception-entry IESB decision and transaction check, cut from the pinned Sail model. -/

namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

private noncomputable def entrySyncControl (target_el : BitVec 2) : SailM (Bool × Bool) := do
  let _sync_errors ← (( do (undefined_bool_at (← occLabel 716) ()) ) : SailM Bool )
  let iesb_req ← (( do (undefined_bool_at (← occLabel 717) ()) ) : SailM Bool )
  let w__6 ← (( do (HaveIESB ()) ) : SailM Bool )
  let (iesb_req, sync_errors) ← (( do
    if (w__6 : Bool)
    then
      (do
        let w__7 ← (( do (SCTLR_read target_el) ) : SailM (BitVec 64) )
        let sync_errors := (((_get_SCTLRType_IESB w__7) == 1#1) : Bool)
        let w__8 ← (( do (HaveDoubleFaultExt ()) ) : SailM Bool )
        let sync_errors ← (( do
          if (w__8 : Bool)
          then
            (do
              if ((sync_errors : Bool) : Bool)
              then (pure true)
              else
                (do
                  (pure ((← do
                        let w__9 ← (( do readReg SCR_EL3 ) : SailM (BitVec 64) )
                        let w__10 ← (( do readReg SCR_EL3 ) : SailM (BitVec 64) )
                        (pure (((((_get_SCR_EL3_Type_EA w__9) +++ (_get_SCR_EL3_Type_NMEA w__10)) == 0b11#2) : Bool)))) && ((target_el == EL3) : Bool)))))
          else (pure (sync_errors)) ) : SailM Bool )
        let w__14 ← (( do
          if ((sync_errors : Bool) : Bool)
          then
            (do
              (InsertIESBBeforeException target_el))
          else (pure false) ) : SailM Bool )
        if (w__14 : Bool)
        then
          (do
            let _ : Unit := (SynchronizeErrors ())
            let iesb_req : Bool := false
            let sync_errors : Bool := false
            (TakeUnmaskedPhysicalSErrorInterrupts iesb_req)
            (pure ((iesb_req, sync_errors))))
        else (pure ((iesb_req, sync_errors))))
    else
      (let sync_errors : Bool := false
      (pure ((iesb_req, sync_errors)))) ) : SailM (Bool × Bool) )
  pure (iesb_req, sync_errors)

public noncomputable def entrySyncPlan (target_el : BitVec 2) : SailM (Bool × Bool) := do
  let _sync_errors ← (( do (undefined_bool_at (← occLabel 716) ()) ) : SailM Bool )
  let _iesb_req ← (( do (undefined_bool_at (← occLabel 717) ()) ) : SailM Bool )
  let w__6 ← (( do (HaveIESB ()) ) : SailM Bool )
  if (w__6 : Bool)
  then
    (do
      let w__7 ← (( do (SCTLR_read target_el) ) : SailM (BitVec 64) )
      let sync_errors := (((_get_SCTLRType_IESB w__7) == 1#1) : Bool)
      let w__8 ← (( do (HaveDoubleFaultExt ()) ) : SailM Bool )
      let sync_errors ← (( do
        if (w__8 : Bool)
        then
          (do
            if ((sync_errors : Bool) : Bool)
            then (pure true)
            else
              (do
                (pure ((← do
                      let w__9 ← (( do readReg SCR_EL3 ) : SailM (BitVec 64) )
                      let w__10 ← (( do readReg SCR_EL3 ) : SailM (BitVec 64) )
                      (pure (((((_get_SCR_EL3_Type_EA w__9) +++ (_get_SCR_EL3_Type_NMEA w__10)) == 0b11#2) : Bool)))) && ((target_el == EL3) : Bool)))))
        else (pure (sync_errors)) ) : SailM Bool )
      let w__14 ← (( do
        if ((sync_errors : Bool) : Bool)
        then
          (do
            (InsertIESBBeforeException target_el))
        else (pure false) ) : SailM Bool )
      pure (w__14, sync_errors))
  else pure (false, false)

public noncomputable def afterSync (el : BitVec 2) (except : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (sync : Bool) : SailM Unit := do
  let w__17 ← (( do
    if ((← do
         (HaveTME ())) : Bool)
    then
      (do
        let w__16 ← (( do readReg TSTATE ) : SailM TMState )
        (pure (((w__16.depth >b 0) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__17 : Bool)
  then
    (do
      let _cause ← (( do (undefined_TMFailure (← occLabel 718) ()) ) : SailM TMFailure )
      let cause : TMFailure :=
        match except.exceptype with
        | .Exception_SoftwareBreakpoint => TMFailure_DBG
        | .Exception_Breakpoint => TMFailure_DBG
        | .Exception_Watchpoint => TMFailure_DBG
        | .Exception_SoftwareStep => TMFailure_DBG
        | _ => TMFailure_ERR
      let cause := cause
      (FailTransaction cause false))
  else (pure (()))
  takeTail el except ret off sync

private theorem takeException_split_control (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (s s1 : State)
    (hEL : haveELB s.regs el = true) (h32 : ELUsingAArch32 el s = .ok false s1)
    (h1r : s1.regs = s.regs) (hle : s.regs.PSTATE.EL.toNat ≤ el.toNat)
    (hH : haltedB s.regs = false) :
    AArch64_TakeException el rec ret off s =
      (entrySyncControl el >>= fun (_, sync) => afterSync el rec ret off sync) s1 := by
  have hge : (el.toNat ≥b s1.regs.PSTATE.EL.toNat) = true := by
    rw [h1r]
    simpa [GE.ge] using hle
  have hH1 : haltedB s1.regs = false := h1r ▸ hH
  simp only [AArch64_TakeException, entrySyncControl, afterSync, takeTail, bind_assoc, pure_bind]
  simp (config := { decide := true }) only [
    bind, EStateM.bind, haveEL_run, hEL, h32, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, pstate_get, ite_true, halted_run, hH1,
    ArmFull.assert, PreSail.assert, hge, ite_false]
  try rfl

private theorem entrySyncControl_comp {α : Type} (el : BitVec 2) (f : Bool → SailM α) :
    (entrySyncControl el >>= fun (_, sync) => f sync) =
      (entrySyncPlan el >>= fun flags =>
        if flags.1 then TakeUnmaskedPhysicalSErrorInterrupts false >>= fun _ => f false else f flags.2) := by
  simp only [entrySyncControl, entrySyncPlan, bind_assoc, pure_bind, ite_bind_eq, Bool.false_eq_true, ite_false]

private theorem afterSync_quiet_proof (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (sync : Bool) (s : State)
    (ht : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0) :
    afterSync el rec ret off sync s = takeTail el rec ret off sync s := by
  rcases ht with hf | hd
  · simp [afterSync, bind, EStateM.bind, HaveTME, isFeatureImplemented_run, hf, pure, EStateM.pure]
  · cases hf : featureAt s.regs .FEAT_TME <;>
      simp [afterSync, bind, EStateM.bind, HaveTME, isFeatureImplemented_run, hf, pure, EStateM.pure,
        readReg, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, hd]

public theorem takeException_runs_plan (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (s s1 : State)
    (hEL : haveELB s.regs el = true) (h32 : ELUsingAArch32 el s = .ok false s1)
    (h1r : s1.regs = s.regs) (hle : s.regs.PSTATE.EL.toNat ≤ el.toNat)
    (hH : haltedB s.regs = false) :
    AArch64_TakeException el rec ret off s =
      (entrySyncPlan el >>= fun flags =>
        if flags.1 then TakeUnmaskedPhysicalSErrorInterrupts false >>= fun _ => afterSync el rec ret off false
        else afterSync el rec ret off flags.2) s1 := by
  rw [takeException_split_control el rec ret off s s1 hEL h32 h1r hle hH,
    entrySyncControl_comp el (afterSync el rec ret off)]

public theorem afterSync_quiet (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (sync : Bool) (s : State)
    (ht : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0) :
    afterSync el rec ret off sync s = takeTail el rec ret off sync s :=
  afterSync_quiet_proof el rec ret off sync s ht

end IsaWitness.Std.Exception.Iesb
