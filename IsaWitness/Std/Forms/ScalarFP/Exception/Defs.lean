/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.ScalarFP.EffectBounds
public import IsaWitness.Std.Forms.ScalarFP.Control
public import IsaWitness.Std.Base.Decode.Binding

@[expose] public section

/-! The scalar FP exception-entry branch and cumulative FPSR writes. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.ScalarFP

def cumulativeBit : FPExc → Nat
  | .FPExc_InvalidOp => 0
  | .FPExc_DivideByZero => 1
  | .FPExc_Overflow => 2
  | .FPExc_Underflow => 3
  | .FPExc_Inexact => 4
  | .FPExc_InputDenorm => 7

def take (el : BitVec 2) (record : ExceptionRecord) : Prog :=
  .call (fun s => .exc (.takeException el record s.regs._PC 0)) (fun _ => .done)

def enter (record : ExceptionRecord) : Prog :=
  askEL2 fun enabled => if enabled then testRegs hcrTge (take EL2 record) (take EL1 record)
    else take EL1 record

private noncomputable def trapTail (except : ExceptionRecord) : SailM Unit := do
  let route_to_el2 ← (( do
    if ((← do (EL2Enabled ())) : Bool)
    then
      (do
        let w__3 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
        (pure ((((_get_HCR_EL2_Type_TGE w__3) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let preferred_exception_return ← (( do (ThisInstrAddr 64) ) : SailM (BitVec 64) )
  let vect_offset : Int := (BitVec.toNat 0x0#4)
  let w__4 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  if (((BitVec.toNat w__4.EL) >b (BitVec.toNat EL1)) : Bool)
  then
    (do
      let w__5 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      (AArch64_TakeException w__5.EL except preferred_exception_return vect_offset))
  else
    (do
      if (route_to_el2 : Bool)
      then (AArch64_TakeException EL2 except preferred_exception_return vect_offset)
      else (AArch64_TakeException EL1 except preferred_exception_return vect_offset))

-- CORE: both ASE branches use TFV=1 in the frozen model.
def trapSyndrome (record : ExceptionRecord) (unknown : BitVec 3)
    (accumulated : BitVec 8) : ExceptionRecord :=
  let syndrome := BitVec.update record.syndrome 23 (Bit 1#1)
  let syndrome := Sail.BitVec.updateSubrange syndrome 10 8 unknown
  let split := (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access accumulated 7])) +++
    Sail.BitVec.extractLsb accumulated 4 0
  let syndrome := Sail.BitVec.updateSubrange syndrome 7 7 (Sail.BitVec.extractLsb split 5 5)
  let syndrome := Sail.BitVec.updateSubrange syndrome 4 0 (Sail.BitVec.extractLsb split 4 0)
  { record with syndrome }

def fpRecord (seed : ExceptionRecord) (space : PASpace) (address : BitVec 56) : ExceptionRecord :=
  { smTrapRecord seed space address with exceptype := .Exception_FPTrappedException, syndrome := 0#25 }

def trapProgram (accumulated : BitVec 8) : Prog :=
  .choose 721 (.model .«ExceptionRecord») fun seed =>
  .choose 137 (.model .«PASpace») fun space =>
  .choose 6 (.bits 56) fun address =>
  .choose 6 (.bits 3) fun unknown =>
  enter (trapSyndrome (fpRecord seed space address) unknown accumulated)

private noncomputable def trapPrefix (accumulated : BitVec 8) : SailM ExceptionRecord := do
  let record ← ExceptionSyndrome .Exception_FPTrappedException
  let unknown ← __UNKNOWN_bits 3
  pure (trapSyndrome record unknown accumulated)

def trapEnabled (except : FPExc) (fpcr : BitVec 64) : Bool :=
  (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access fpcr
    (Sail.Int.toNatChecked ((cumulativeBit except : Int) + 8))])) == 1#1

def setCumulative (except : FPExc) (r : Regs) : Regs :=
  { r with FPSR := BitVec.update r.FPSR (cumulativeBit except) (Bit 1#1) }

def takeFP (except : FPExc) : Prog :=
  .choose 6 (.bits 8) fun accumulated =>
    .bump 8 (trapProgram (BitVec.update accumulated (cumulativeBit except) (Bit 1#1)))

def exceptionGate (except : FPExc) (fpcr : BitVec 64) (signal flag : Prog) : Prog :=
  if trapEnabled except fpcr then
    testRegs streaming (askFullA64 (fun full => if full then signal else flag)) signal
  else flag

noncomputable def signal (except : FPExc) : SailM Unit := do
  let accumulated ← GetAccumulatedFPExceptions ()
  let accumulated := BitVec.update accumulated (cumulativeBit except) (Bit 1#1)
  let supported ← __IMPDEF_boolean "Support trapping of floating-point exceptions"
  if supported then do
    let a32 ← UsingAArch32 ()
    if a32 then AArch32_FPTrappedException accumulated
    else
      let ase ← IsASEInstruction ()
      AArch64_FPTrappedException ase accumulated
  else pure ()

private noncomputable def stickyModel (except : FPExc) : SailM Unit := do
  let a32 ← UsingAArch32 ()
  if a32 then do
    let fpscr ← FPSCR_read__1 ()
    FPSCR_write (Mk_FPSCR_Type (Sail.BitVec.updateSubrange fpscr (cumulativeBit except)
      (cumulativeBit except) (Sail.BitVec.castWidth 1#1)))
  else
    let fpsr ← readReg Register.FPSR
    writeReg Register.FPSR (BitVec.update fpsr (cumulativeBit except) (Bit 1#1))

private noncomputable def shouldTrap (except : FPExc) (fpcr : BitVec 64) : SailM Bool := do
  if trapEnabled except fpcr then
    let enabled ← if !(← HaveSME ()) then pure true else do
      let pstate ← readReg Register.PSTATE
      pure (pstate.SM == 0#1)
    if enabled then pure true else IsFullA64Enabled ()
  else pure false

private noncomputable def processModel (except : FPExc) (fpcr : BitVec 64) : SailM Unit := do
  let _ ← undefined_bool_at (← occLabel 890) ()
  let trap ← shouldTrap except fpcr
  if trap then signal except else stickyModel except

private def exceptionPlan (except : FPExc) (fpcr : BitVec 64) (r : Regs) : Bool × List Nat :=
  if trapEnabled except fpcr then
    if streaming r then fullA64Plan r else (true, [])
  else (false, [])

end IsaWitness.Std.Forms.ScalarFP
