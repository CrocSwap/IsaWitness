/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.System.Core.Defs
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Model.Agree
public import IsaWitness.Std.Kit.Memory.Internal.AccDescEL0

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.Forms.System.HaltControl

set_option autoImplicit false
set_option maxRecDepth 8192

def edscr (r : Regs) : BitVec 32 :=
  Sail.BitVec.updateSubrange (Register._EDSCR.get r) 30 29 (BitVec.slice (Register.MDCCSR_EL0.get r) 29 2)

def hde (r : Regs) : Bool := _get_EDSCR_Type_HDE (edscr r) != 0#1

def locked (r : Regs) : Bool :=
  featureAt r .FEAT_DoubleLock &&
    (_get_OSDLR_EL1_Type_DLK (Register.OSDLR_EL1.get r) == 1#1) &&
    (_get_DBGPRCR_EL1_Type_CORENPDRQ (Register.DBGPRCR_EL1.get r) == 0#1) && !haltedAt r

def lockSites (r : Regs) : List Nat :=
  if featureAt r .FEAT_DoubleLock then
    if hasEL3 r then [490, 487, 488] else [487, 488]
  else []

def external (r : Regs) : Bool :=
  let dbgen := Register.DBGEN.get r == .Signal_High
  match Mem.security0 r with
  | .SS_NonSecure => dbgen
  | .SS_Secure => dbgen && (Register.SPIDEN.get r == .Signal_High)
  | .SS_Realm => featureAt r .FEAT_RME && dbgen && (Register.RLPIDEN.get r == .Signal_High)
  | .SS_Root => false

def sites (r : Regs) : List Nat :=
  if hde r && !haltedAt r then lockSites r ++ (if locked r then [] else Mem.security0Sites r) else []

def haltingAllowed (r : Regs) : Bool := !haltedAt r && !locked r && external r

def allowed (r : Regs) : Bool := hde r && haltingAllowed r

def reads : List Loc :=
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_64 .OSDLR_EL1, .bBitVec_64 .DBGPRCR_EL1,
   .bSignal .DBGEN, .bSignal .SPIDEN, .bSignal .RLPIDEN] ++ BtiStep.btiReads

def undefinedExit : Prog := .raise (fun _ => .Error_Undefined ())

def finish : Prog := .call (fun _ => .debug .haltInstruction) (fun _ => .done)

def prog (bti : Bool) : Prog :=
  .skip sites (.test (fun s => allowed s.regs) (markCompatible bti finish) (EodCases.eodW bti undefinedExit))

end IsaWitness.Std.Forms.System.HaltControl
