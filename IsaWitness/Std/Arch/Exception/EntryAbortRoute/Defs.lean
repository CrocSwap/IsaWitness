module
public import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff

/-! Definitions of `IsaWitness.Std.Arch.Exception.EntryAbortRoute` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.EntryAbortRoute`). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The actual instruction-abort producer with the final TakeException supplied as a continuation. -/
def instructionAbortRoute (onEntry : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit) (vaddress : (BitVec 64)) (fault : FaultRecord) : SailM Unit := do
  let _route_to_el2 ← (( do (undefined_bool_at (← occLabel 875) ()) ) : SailM Bool )
  let w__0 ← (( do (HaveDoubleFaultExt ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      ArmFull.assert (bne fault.statuscode .Fault_AsyncExternal) "sail-inputs/03-v8_base.sail:15030.54-15030.55")
  else (pure (()))
  let _target_el ← (( do (undefined_bitvector_at (← occLabel 876) 2) ) : SailM (BitVec 2) )
  let w__1 ← (( do (IsExternalAbort__1 fault) ) : SailM Bool )
  let target_el ← (( do
    if (w__1 : Bool)
    then
      (do
        (AArch64_SyncExternalAbortTarget fault))
    else
      (do
        let route_to_el2 ← (( do
          if ((← do
               if ((← do
                    (EL2Enabled ())) : Bool)
               then
                 (do
                   if ((← do
                        let w__4 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                        (pure (((w__4.EL == EL0) : Bool)))) : Bool)
                   then (pure true)
                   else
                     (do
                       let w__5 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                       (pure (((w__5.EL == EL1) : Bool)))))
               else (pure false)) : Bool)
          then
            (do
              if ((← do
                   if ((← do
                        let w__8 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                        (pure ((((_get_HCR_EL2_Type_TGE w__8) == 1#1) : Bool)))) : Bool)
                   then (pure true)
                   else
                     (do
                       if ((← do
                            (pure ((← do
                                  (HaveRME ())) && ((BEq.beq fault.gpcf.gpf GPCF.GPCF_Fail) : Bool)))) : Bool)
                       then
                         (do
                           let w__11 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                           (pure ((((_get_HCR_EL2_Type_GPF w__11) == 1#1) : Bool))))
                       else (pure false))) : Bool)
              then (pure true)
              else
                (do
                  (IsSecondStage fault)))
          else (pure false) ) : SailM Bool )
        let w__16 ← (( do readReg Register.PSTATE ) : SailM ProcState )
        if ((w__16.EL == EL3) : Bool)
        then (pure (EL3))
        else
          (do
            let w__18 ← (( do
              (pure ((← do
                    let w__17 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                    (pure (((w__17.EL == EL2) : Bool)))) || route_to_el2)) ) : SailM Bool )
            let target_el : (BitVec 2) :=
              if (w__18 : Bool)
              then EL2
              else EL1
            (pure (target_el)))) ) : SailM (BitVec 2) )
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let _vect_offset ← (( do (undefined_int_at (← occLabel 877) ()) ) : SailM Int )
  let w__21 ← (( do
    if ((← do
         (IsExternalAbort__1 fault)) : Bool)
    then
      (do
        (AArch64_RouteToSErrorOffset target_el))
    else (pure false) ) : SailM Bool )
  let vect_offset : Int :=
    if (w__21 : Bool)
    then (BitVec.toNat 0x180#12)
    else (BitVec.toNat 0x0#4)
  let vect_offset : Int := vect_offset
  let except ← (( do (AArch64_AbortSyndrome Exception.Exception_InstructionAbort fault vaddress target_el) )
    : SailM ExceptionRecord )
  (take_exception (some fault))
  (onEntry target_el except preferred_exception_return vect_offset)

end IsaWitness.Std.Exception
