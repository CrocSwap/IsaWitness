/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.SysTableFpGate
public import IsaWitness.Std.Arch.SysTableFgt

@[expose] public section

/-! Exact EL0 FP system-register control and value model equations. -/
-- CORE: preserve the oracle state after each control query and bind the actual system-access syndrome.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess ArmFull.exception

namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

inductive FpGate where
  | pass | undefined | trap (el : BitVec 2) (ec : Int)

def fpEdscr (r : Regs) : BitVec 32 :=
  Sail.BitVec.updateSubrange (Register._EDSCR.get r) 30 29 (BitVec.slice (Register.MDCCSR_EL0.get r) 29 2)

def fpTrap1 (r : Regs) : Bool :=
  !(el2At r && hostBits r) && _get_CPACR_EL1_Type_FPEN (Register.CPACR_EL1.get r) != 3#2

def fpTrap2a (r : Regs) : Bool :=
  el2At r && hostBits r && _get_CPTR_EL2_Type_FPEN (Register.CPTR_EL2.get r) != 3#2

def fpTrap2b (r : Regs) : Bool :=
  el2At r && _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) == 1#1 &&
    Sail.BitVec.extractLsb (_get_CPTR_EL2_Type_FPEN (Register.CPTR_EL2.get r)) 0 0 == 0#1

def fpTrap2c (r : Regs) : Bool :=
  el2At r && _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) != 1#1 &&
    _get_CPTR_EL2_Type_TFP (Register.CPTR_EL2.get r) == 1#1

def fpTrap3 (r : Regs) : Bool := hasEL3 r && _get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get r) == 1#1

def fpGateAt (r : Regs) : Nat × FpGate :=
  if fpTrap1 r then
    (2, if el2At r && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 1#1 then .trap EL2 0 else .trap EL1 7)
  else if fpTrap2a r then (2, .trap EL2 7)
  else if fpTrap2b r then (3, .trap EL2 7)
  else if fpTrap2c r then (4, .trap EL2 7)
  else if fpTrap3 r then
    (4, if haltedAt r && _get_EDSCR_Type_SDD (fpEdscr r) == 1#1 then .undefined else .trap EL3 7)
  else (4, .pass)

def fpQuerySites (r : Regs) (n : Nat) : List Nat := (List.replicate n (el2Sites r)).flatten

def fpQueryState (s : State) (n : Nat) : State := skipState (fpQuerySites s.regs n) s

open IsaWitness.Std.Forms.AddSubShift

def fpAllowed (r : Regs) : Bool :=
  match (fpGateAt r).2 with
  | .pass => true
  | _ => false

def fpReadSites (r : Regs) : List Nat := [2895, 2896] ++ fpQuerySites r (fpGateAt r).1
def fpWriteSites (r : Regs) : List Nat := writeSites r ++ fpQuerySites r (fpGateAt r).1

def fpResolved (gate : FpGate) (sites : List Nat) (s success : State) :
    EStateM.Result (Sail.Error ArmFull.exception) State Unit :=
  match gate with
  | .pass => .ok () success
  | .trap el ec => (trapProg sites el ec).run s
  | .undefined => (Prog.skip (fun _ => sites) (.raise (fun _ => .Error_Undefined ()))).run s

def fpWriteAction (t : BitVec 5) (put : BitVec 64 → Regs → Regs) : SailM Unit :=
  fun w => .ok () { w with regs := put (rd64 t w.regs) w.regs }

def fpcrReadValue (v : BitVec 64) : BitVec 64 := v &&& ~~~0xFFFFFFFFF80040F8#64

def fpsrReadValue (v : BitVec 64) : BitVec 64 := v &&& ~~~0xFFFFFFFF07FFFF60#64

def fpcrWriteValue (old v : BitVec 64) : BitVec 64 :=
  let x := Sail.BitVec.updateSubrange old 7 0 (BitVec.slice v 0 8)
  let x := Sail.BitVec.updateSubrange x 14 13 (BitVec.slice v 13 2)
  let x := BitVec.update x 19 (Bit (BitVec.slice v 19 1))
  let x := Sail.BitVec.updateSubrange x 63 22 (BitVec.slice v 22 42)
  let x := Sail.BitVec.updateSubrange x 21 20 (_get_FPCR_Type_Stride v)
  let x := Sail.BitVec.updateSubrange x 18 16 (_get_FPCR_Type_length v)
  let x := Sail.BitVec.updateSubrange x 15 15 (_get_FPCR_Type_IDE v)
  let x := Sail.BitVec.updateSubrange x 12 12 (_get_FPCR_Type_IXE v)
  let x := Sail.BitVec.updateSubrange x 11 11 (_get_FPCR_Type_UFE v)
  let x := Sail.BitVec.updateSubrange x 10 10 (_get_FPCR_Type_OFE v)
  let x := Sail.BitVec.updateSubrange x 9 9 (_get_FPCR_Type_DZE v)
  Sail.BitVec.updateSubrange x 8 8 (_get_FPCR_Type_IOE v)

def fpcrPut (v : BitVec 64) (r : Regs) : Regs :=
  { r with FPCR := fpcrWriteValue r.FPCR v }

def fpsrPut (v : BitVec 64) (r : Regs) : Regs :=
  { r with FPSR := v }

end
end IsaWitness.Std.SysTable
