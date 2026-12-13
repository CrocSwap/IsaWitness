/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Arch.Interface.Exception.EntryFps
public import IsaWitness.Arch.Interface.Exception.SveRestore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg4Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Vo
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.Arch.Interface.Exception.Drive
public import ArmFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.IntHook
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Post5Split
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Exception.Defs.EntryReportRuns
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10
`IsaWitness.Std.Arch.Exception.Defs.EntryInterruptRoutes` that ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false
abbrev EntryContinuation := BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit

def physicalSErrorRoute (next : EntryContinuation) (implicit_esb : Bool) : SailM Unit := do
  let route_to_el3 ← (( do
    if ((← do
         (HaveEL EL3)) : Bool)
    then
      (do
        let w__1 ← (( do readReg SCR_EL3 ) : SailM (BitVec 64) )
        (pure ((((_get_SCR_EL3_Type_EA w__1) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let route_to_el2 ← (( do
    if ((← do
         if ((← do
              if ((← do
                   let w__2 ← (( do readReg PSTATE ) : SailM ProcState )
                   (pure (((w__2.EL == EL0) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__3 ← (( do readReg PSTATE ) : SailM ProcState )
                  (pure (((w__3.EL == EL1) : Bool))))) : Bool)
         then
           (do
             (EL2Enabled ()))
         else (pure false)) : Bool)
    then
      (do
        if ((← do
             let w__7 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
             (pure ((((_get_HCR_EL2_Type_TGE w__7) == 1#1) : Bool)))) : Bool)
        then (pure true)
        else
          (do
            if ((← do
                 let w__8 ← (( do (IsInHost ()) ) : SailM Bool )
                 (pure (((! w__8) : Bool)))) : Bool)
            then
              (do
                let w__9 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                (pure ((((_get_HCR_EL2_Type_AMO w__9) == 1#1) : Bool))))
            else (pure false)))
    else (pure false) ) : SailM Bool )
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset : Int := (BitVec.toNat 0x180#12)
  let _target_el ← (( do (undefined_bitvector_at (← occLabel 2419) 2) ) : SailM (BitVec 2) )
  let w__13 ← (( do
    (pure ((← do
          let w__12 ← (( do readReg PSTATE ) : SailM ProcState )
          (pure (((w__12.EL == EL3) : Bool)))) || route_to_el3)) ) : SailM Bool )
  let target_el ← (( do
    if (w__13 : Bool)
    then (pure (EL3))
    else
      (do
        let w__15 ← (( do
          (pure ((← do
                let w__14 ← (( do readReg PSTATE ) : SailM ProcState )
                (pure (((w__14.EL == EL2) : Bool)))) || route_to_el2)) ) : SailM Bool )
        let target_el : (BitVec 2) :=
          if (w__15 : Bool)
          then EL2
          else EL1
        (pure (target_el))) ) : SailM (BitVec 2) )
  let except ← (( do (ExceptionSyndrome .Exception_SError) ) : SailM ExceptionRecord )
  let syndrome ← (( do (AArch64_PhysicalSErrorSyndrome implicit_esb) ) : SailM (BitVec 25) )
  let w__16 ← (( do (IsSErrorEdgeTriggered ()) ) : SailM Bool )
  let _ : Unit :=
    if (w__16 : Bool)
    then (ClearPendingPhysicalSError ())
    else ()
  let except : ExceptionRecord := { except with syndrome := syndrome }
  (next target_el except preferred_exception_return vect_offset)

def virtualSErrorRoute (next : EntryContinuation) (_ : Unit) : SailM Unit := do
  let _impdef_syndrome ← (( do (undefined_bool_at (← occLabel 2420) ()) ) : SailM Bool )
  let w__4 ← (( do
    if ((← do
         if ((← do
              let w__0 ← (( do readReg PSTATE ) : SailM ProcState )
              (pure (((w__0.EL == EL0) : Bool)))) : Bool)
         then (pure true)
         else
           (do
             let w__1 ← (( do readReg PSTATE ) : SailM ProcState )
             (pure (((w__1.EL == EL1) : Bool))))) : Bool)
    then
      (do
        (EL2Enabled ()))
    else (pure false) ) : SailM Bool )
  ArmFull.assert w__4 "sail-inputs/03-v8_base.sail:34196.63-34196.64"
  let w__7 ← (( do
    if ((← do
         let w__5 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
         (pure ((((_get_HCR_EL2_Type_TGE w__5) == 0#1) : Bool)))) : Bool)
    then
      (do
        let w__6 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
        (pure ((((_get_HCR_EL2_Type_AMO w__6) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  ArmFull.assert w__7 "sail-inputs/03-v8_base.sail:34197.52-34197.53"
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset : Int := (BitVec.toNat 0x180#12)
  let except ← (( do (ExceptionSyndrome .Exception_SError) ) : SailM ExceptionRecord )
  let w__8 ← (( do (HaveRASExt ()) ) : SailM Bool )
  let except ← (( do
    if (w__8 : Bool)
    then
      (do
        let w__9 ← (( do readReg VSESR_EL2 ) : SailM (BitVec 64) )
        let except :=
          ({ except with syndrome := (BitVec.update except.syndrome 24
              (Bit (_get_VSESR_EL2_Type_IDS w__9))) } : ExceptionRecord)
        let w__10 ← (( do readReg VSESR_EL2 ) : SailM (BitVec 64) )
        let except :=
          ({ except with syndrome := (Sail.BitVec.updateSubrange except.syndrome 23 0
              (_get_VSESR_EL2_Type_ISS w__10)) } : ExceptionRecord)
        (pure (except)))
    else
      (do
        let syndrome ← (( do (__IMPDEF_bits 25 "Virtual SError syndrome") ) : SailM (BitVec 25) )
        let impdef_syndrome : Bool :=
          ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access syndrome 24)])) == 1#1)
        let except : ExceptionRecord :=
          if (impdef_syndrome : Bool)
          then { except with syndrome := syndrome }
          else except
        (pure (except))) ) : SailM ExceptionRecord )
  (ClearPendingVirtualSError ())
  (next EL1 except preferred_exception_return vect_offset)

def physicalIRQRoute (next : EntryContinuation) (_ : Unit) : SailM Unit := do
  let route_to_el3 ← (( do
    if ((← do
         (HaveEL EL3)) : Bool)
    then
      (do
        let w__1 ← (( do readReg SCR_EL3 ) : SailM (BitVec 64) )
        (pure ((((_get_SCR_EL3_Type_IRQ w__1) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let route_to_el2 ← (( do
    if ((← do
         if ((← do
              if ((← do
                   let w__2 ← (( do readReg PSTATE ) : SailM ProcState )
                   (pure (((w__2.EL == EL0) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__3 ← (( do readReg PSTATE ) : SailM ProcState )
                  (pure (((w__3.EL == EL1) : Bool))))) : Bool)
         then
           (do
             (EL2Enabled ()))
         else (pure false)) : Bool)
    then
      (do
        if ((← do
             let w__7 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
             (pure ((((_get_HCR_EL2_Type_TGE w__7) == 1#1) : Bool)))) : Bool)
        then (pure true)
        else
          (do
            let w__8 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
            (pure ((((_get_HCR_EL2_Type_IMO w__8) == 1#1) : Bool)))))
    else (pure false) ) : SailM Bool )
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset : Int := (BitVec.toNat 0x80#8)
  let except ← (( do (ExceptionSyndrome .Exception_IRQ) ) : SailM ExceptionRecord )
  if (route_to_el3 : Bool)
  then
    (do
      (next EL3 except preferred_exception_return vect_offset))
  else
    (do
      let w__11 ← (( do
        (pure ((← do
              let w__10 ← (( do readReg PSTATE ) : SailM ProcState )
              (pure (((w__10.EL == EL2) : Bool)))) || route_to_el2)) ) : SailM Bool )
      if (w__11 : Bool)
      then
        (do
          let w__12 ← (( do readReg PSTATE ) : SailM ProcState )
          ArmFull.assert (w__12.EL != EL3) "sail-inputs/03-v8_base.sail:34227.31-34227.32"
          (next EL2 except preferred_exception_return vect_offset))
      else
        (do
          let w__15 ← (( do
            if ((← do
                 let w__13 ← (( do readReg PSTATE ) : SailM ProcState )
                 (pure (((w__13.EL == EL0) : Bool)))) : Bool)
            then (pure true)
            else
              (do
                let w__14 ← (( do readReg PSTATE ) : SailM ProcState )
                (pure (((w__14.EL == EL1) : Bool)))) ) : SailM Bool )
          ArmFull.assert w__15 "sail-inputs/03-v8_base.sail:34230.50-34230.51"
          (next EL1 except preferred_exception_return vect_offset)))

def virtualIRQRoute (next : EntryContinuation) (_ : Unit) : SailM Unit := do
  let w__4 ← (( do
    if ((← do
         if ((← do
              let w__0 ← (( do readReg PSTATE ) : SailM ProcState )
              (pure (((w__0.EL == EL0) : Bool)))) : Bool)
         then (pure true)
         else
           (do
             let w__1 ← (( do readReg PSTATE ) : SailM ProcState )
             (pure (((w__1.EL == EL1) : Bool))))) : Bool)
    then
      (do
        (EL2Enabled ()))
    else (pure false) ) : SailM Bool )
  ArmFull.assert w__4 "sail-inputs/03-v8_base.sail:34238.63-34238.64"
  let w__7 ← (( do
    if ((← do
         let w__5 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
         (pure ((((_get_HCR_EL2_Type_TGE w__5) == 0#1) : Bool)))) : Bool)
    then
      (do
        let w__6 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
        (pure ((((_get_HCR_EL2_Type_IMO w__6) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  ArmFull.assert w__7 "sail-inputs/03-v8_base.sail:34239.52-34239.53"
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset : Int := (BitVec.toNat 0x80#8)
  let except ← (( do (ExceptionSyndrome .Exception_IRQ) ) : SailM ExceptionRecord )
  (next EL1 except preferred_exception_return vect_offset)

def physicalFIQRoute (next : EntryContinuation) (_ : Unit) : SailM Unit := do
  let route_to_el3 ← (( do
    if ((← do
         (HaveEL EL3)) : Bool)
    then
      (do
        let w__1 ← (( do readReg SCR_EL3 ) : SailM (BitVec 64) )
        (pure ((((_get_SCR_EL3_Type_FIQ w__1) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let route_to_el2 ← (( do
    if ((← do
         if ((← do
              if ((← do
                   let w__2 ← (( do readReg PSTATE ) : SailM ProcState )
                   (pure (((w__2.EL == EL0) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__3 ← (( do readReg PSTATE ) : SailM ProcState )
                  (pure (((w__3.EL == EL1) : Bool))))) : Bool)
         then
           (do
             (EL2Enabled ()))
         else (pure false)) : Bool)
    then
      (do
        if ((← do
             let w__7 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
             (pure ((((_get_HCR_EL2_Type_TGE w__7) == 1#1) : Bool)))) : Bool)
        then (pure true)
        else
          (do
            let w__8 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
            (pure ((((_get_HCR_EL2_Type_FMO w__8) == 1#1) : Bool)))))
    else (pure false) ) : SailM Bool )
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset : Int := (BitVec.toNat 0x100#12)
  let except ← (( do (ExceptionSyndrome .Exception_FIQ) ) : SailM ExceptionRecord )
  if (route_to_el3 : Bool)
  then
    (do
      (next EL3 except preferred_exception_return vect_offset))
  else
    (do
      let w__11 ← (( do
        (pure ((← do
              let w__10 ← (( do readReg PSTATE ) : SailM ProcState )
              (pure (((w__10.EL == EL2) : Bool)))) || route_to_el2)) ) : SailM Bool )
      if (w__11 : Bool)
      then
        (do
          let w__12 ← (( do readReg PSTATE ) : SailM ProcState )
          ArmFull.assert (w__12.EL != EL3) "sail-inputs/03-v8_base.sail:34257.31-34257.32"
          (next EL2 except preferred_exception_return vect_offset))
      else
        (do
          let w__15 ← (( do
            if ((← do
                 let w__13 ← (( do readReg PSTATE ) : SailM ProcState )
                 (pure (((w__13.EL == EL0) : Bool)))) : Bool)
            then (pure true)
            else
              (do
                let w__14 ← (( do readReg PSTATE ) : SailM ProcState )
                (pure (((w__14.EL == EL1) : Bool)))) ) : SailM Bool )
          ArmFull.assert w__15 "sail-inputs/03-v8_base.sail:34260.50-34260.51"
          (next EL1 except preferred_exception_return vect_offset)))

def virtualFIQRoute (next : EntryContinuation) (_ : Unit) : SailM Unit := do
  let w__4 ← (( do
    if ((← do
         if ((← do
              let w__0 ← (( do readReg PSTATE ) : SailM ProcState )
              (pure (((w__0.EL == EL0) : Bool)))) : Bool)
         then (pure true)
         else
           (do
             let w__1 ← (( do readReg PSTATE ) : SailM ProcState )
             (pure (((w__1.EL == EL1) : Bool))))) : Bool)
    then
      (do
        (EL2Enabled ()))
    else (pure false) ) : SailM Bool )
  ArmFull.assert w__4 "sail-inputs/03-v8_base.sail:34268.63-34268.64"
  let w__7 ← (( do
    if ((← do
         let w__5 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
         (pure ((((_get_HCR_EL2_Type_TGE w__5) == 0#1) : Bool)))) : Bool)
    then
      (do
        let w__6 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
        (pure ((((_get_HCR_EL2_Type_FMO w__6) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  ArmFull.assert w__7 "sail-inputs/03-v8_base.sail:34269.52-34269.53"
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset : Int := (BitVec.toNat 0x100#12)
  let except ← (( do (ExceptionSyndrome .Exception_FIQ) ) : SailM ExceptionRecord )
  (next EL1 except preferred_exception_return vect_offset)

/-- The six stock AArch64 interrupt callers, with the final exception entry supplied as a
  continuation. -/
def ordinaryInterruptRoute (kind : Exception) (virtual esb : Bool)
    (next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit) : SailM Unit :=
  match kind with
  | .Exception_IRQ => if virtual then virtualIRQRoute next () else physicalIRQRoute next ()
  | .Exception_FIQ => if virtual then virtualFIQRoute next () else physicalFIQRoute next ()
  | .Exception_SError =>
      if virtual then virtualSErrorRoute next () else physicalSErrorRoute next esb
  | _ => pure ()

/-- Stock action selected by IRQ, FIQ or SError and the virtual/physical route bit. -/
def ordinaryInterruptCaller (kind : Exception) (virtual esb : Bool) : SailM Unit :=
  match kind with
  | .Exception_IRQ =>
      if virtual then AArch64_TakeVirtualIRQException () else AArch64_TakePhysicalIRQException ()
  | .Exception_FIQ =>
      if virtual then AArch64_TakeVirtualFIQException () else AArch64_TakePhysicalFIQException ()
  | .Exception_SError => if virtual then AArch64_TakeVirtualSErrorException ()
      else AArch64_TakePhysicalSErrorException esb
  | _ => pure ()

end IsaWitness.Std.Exception
