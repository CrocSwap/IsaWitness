/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Branch.CompareCore.Defs
public import IsaWitness.Std.Kit.FeatureGate
public import IsaWitness.Std.Model.Agree

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std
namespace IsaWitness.Std.Forms.System.TimedWaitBody

set_option autoImplicit false

def reads : List Loc := [.field .FeatureImpl, .bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0] ++
  BtiStep.btiReads ++ (List.finRange 31).map Loc.gpr

def wait (interrupt : Bool) (timeout : BitVec 64) : Prog :=
  .call (fun _ => .userSys (.timedWait (if interrupt then .interrupt timeout else .event timeout)))
    (fun _ => .done)

def onHalt (interrupt : Bool) (timeout : BitVec 64) : Prog :=
  .choose 514 .bool (fun skip =>
    if skip then .raise (fun _ => .Error_ExceptionTaken ()) else wait interrupt timeout)

def prog (interrupt : Bool) (rd : BitVec 5) : Prog :=
  .peek (Forms.Branch.Compare.gprValue rd.toNat) fun timeout =>
    .test (fun s => haltedAt s.regs) (onHalt interrupt timeout) (wait interrupt timeout)

end IsaWitness.Std.Forms.System.TimedWaitBody
