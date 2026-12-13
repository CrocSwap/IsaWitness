/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10
`IsaWitness.Std.Arch.Exception.Internal.EntryIesbControl` that ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception.Iesb
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions Register TMFailure
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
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
                      (pure (((((_get_SCR_EL3_Type_EA w__9) +++ (_get_SCR_EL3_Type_NMEA w__10)) ==
                          0b11#2) : Bool)))) && ((target_el == EL3) : Bool)))))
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

end IsaWitness.Std.Exception.Iesb
