/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWritePhaseEffects
public import IsaWitness.Std.Model.Closure.Core
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Chip.GB10.MsrWritePhase
import all IsaWitness.Chip
import all IsaWitness.Chip.Discharge
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Agreement.Internal.FlagQueryAgreement
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrPhaseAgreement
import all IsaWitness.Std.Arch.SysTableFpModel
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SystemWritePhase
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite00
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite01
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite02
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite03
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite04
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite05
import Lean

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
/- Derive cycle-phase preservation for every actual register write called by
one generated dispatch segment. Existing exact EL0 exits are used directly. -/
open Lean Elab Command in
elab "#msr_write_phase_segment " source:ident : command => do
  let env ← getEnv
  let root ← liftCoreM (resolveGlobalConstNoOverload source)
  let some (.defnInfo dispatcher) := env.find? root | throwError "expected a Sail dispatcher definition"
  let prefixName := `IsaWitness.Chip.GB10.MsrPhase.Known
  let handlers := dispatcher.value.getUsedConstants.filter fun n =>
    (`ArmFull.Functions).isPrefixOf n && n.getString!.contains "_SysRegWrite_"
  if handlers.isEmpty then throwError "the dispatcher has no register-write handlers"
  let mut exits : Nat := 0
  for n in handlers do
    let handler := mkCIdent n
    let name := mkIdent (`_root_ ++ prefixName ++ n)
    let exactName := `IsaWitness.Std.UserView.Decode.SystemEl0Undefined ++ .mkSimple (n.getString! ++ "_el0")
    if (← getEnv).contains (prefixName ++ n) then continue
    if (← getEnv).contains exactName then
      let receipt := mkCIdent exactName
      elabCommand (← `(command|
        theorem $name (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
            (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
            Keeps ($handler el op0 op1 crn op2 crm t) :=
          direct_undefined ($receipt el op0 op1 crn op2 crm t)))
      exits := exits + 1
    else
      elabCommand (← `(command|
        set_option maxHeartbeats 900000 in
        theorem $name (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
            (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
            Keeps ($handler el op0 op1 crn op2 crm t) := by
          unfold $handler
          msr_steps_no_unfold))
  let name := mkIdent (`_root_ ++ prefixName ++ root)
  let dispatcherRef := mkCIdent root
  elabCommand (← `(command|
    set_option maxHeartbeats 6000000 in
    theorem $name (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
        (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
        Keeps ($dispatcherRef el op0 op1 crn op2 crm t) := by
      unfold $dispatcherRef
      msr_steps_no_unfold))
  logInfo m!"{root} uses {handlers.size} actual write handlers, including {exits} exact EL0 exits"


end IsaWitness.Chip.GB10.MsrPhase
end
