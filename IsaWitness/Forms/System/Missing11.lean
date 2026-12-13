/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Model.Add2
public import IsaWitness.ModelIface.Core.Interface.RegGet
public import IsaWitness.ModelIface.Core.Interface.RegGet2
public import IsaWitness.Forms.Common.Data0
public import IsaWitness.Forms.Common.Data1
public import IsaWitness.Forms.Common.Data2

/-!
# FormData for all 11 missing System forms (D886 CP2)

Verbatim port of v10 `FormData` definitions for `dcps1`, `dcps2`, `dcps3`, `wfet`, `wfit`,
`sys`, `sysl`, `sysp`, `mrs`, `msr_reg` (zero edits to existing `Forms` files).
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
set_option autoImplicit false
set_option linter.unusedVariables false

namespace IsaWitness.Forms.System.Missing11

def undefinedExit : Prog := .raise (fun _ => .Error_Undefined ())

def debugChangeBody (target : BitVec 2) (bti : Bool) : Prog :=
  .test (fun s => haltedAt s.regs)
    (EodCases.eodW bti (.call (fun _ => .debug (.changeState target)) (fun _ => .done)))
    (EodCases.eodW bti undefinedExit)

namespace Dcps1
abbrev form : Form := .dcps1_aarch64_instrs_system_exceptions_debug_exception
structure Fields where imm16 : BitVec 16
def encode (x : Fields) : BitVec 32 := 1701#11 +++ x.imm16 +++ 1#5
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases (fun b _ => debugChangeBody 1#2 b) form.seeIndex []
  reads := BtiStep.btiReads
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .debug]
  choices := []
  raises := true
  raiseKinds := [.undefined]
  invisible := []
end Dcps1

namespace Dcps2
abbrev form : Form := .dcps2_aarch64_instrs_system_exceptions_debug_exception
structure Fields where imm16 : BitVec 16
def encode (x : Fields) : BitVec 32 := 1701#11 +++ x.imm16 +++ 2#5
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases (fun b _ => debugChangeBody 2#2 b) form.seeIndex []
  reads := BtiStep.btiReads
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .debug]
  choices := []
  raises := true
  raiseKinds := [.undefined]
  invisible := []
end Dcps2

namespace Dcps3
abbrev form : Form := .dcps3_aarch64_instrs_system_exceptions_debug_exception
structure Fields where imm16 : BitVec 16
def encode (x : Fields) : BitVec 32 := 1701#11 +++ x.imm16 +++ 3#5
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases (fun b _ => debugChangeBody 3#2 b) form.seeIndex []
  reads := BtiStep.btiReads
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .debug]
  choices := []
  raises := true
  raiseKinds := [.undefined]
  invisible := []
end Dcps3

def timedWaitReads : List Loc :=
  [.field .FeatureImpl, .bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0] ++
  BtiStep.btiReads ++ (List.finRange 31).map Loc.gpr

def timedWaitProg (interrupt : Bool) (rd : BitVec 5) : Prog :=
  .peek (Forms.Branch.Compare.gprValue rd.toNat) fun timeout =>
    let wait : Prog :=
      .call (fun _ => .userSys (.timedWait (if interrupt then .interrupt timeout
        else .event timeout))) (fun _ => .done)
    let onHalt : Prog :=
      .choose 514 .bool (fun skip =>
        if skip then .raise (fun _ => .Error_ExceptionTaken ()) else wait)
    .test (fun s => haltedAt s.regs) onHalt wait

namespace Wfet
abbrev form : Form := .wfet_aarch64_instrs_system_sysinstwithreg_wfet
structure Fields where rd : BitVec 5
def encode (x : Fields) : BitVec 32 := 111679616#27 +++ x.rd
def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_WFxT)
    (EodCases.eodW bti (timedWaitProg false x.rd))
    (EodCases.eodW bti undefinedExit)
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body form.seeIndex []
  reads := timedWaitReads
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .timedWait]
  choices := [514]
  raises := true
  raiseKinds := [.undefined, .exceptionTaken]
  invisible := []
end Wfet

namespace Wfit
abbrev form : Form := .wfit_aarch64_instrs_system_sysinstwithreg_wfit
structure Fields where rd : BitVec 5
def encode (x : Fields) : BitVec 32 := 111679617#27 +++ x.rd
def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_WFxT)
    (EodCases.eodW bti (timedWaitProg true x.rd))
    (EodCases.eodW bti undefinedExit)
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body form.seeIndex []
  reads := timedWaitReads
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .timedWait]
  choices := [514]
  raises := true
  raiseKinds := [.undefined, .exceptionTaken]
  invisible := []
end Wfit

def sysSeq (c1 c2 : Call Unit) : Prog :=
  .call (fun _ => c1) (fun _ => .call (fun _ => c2) (fun _ => .done))

namespace Sys
abbrev form : Form := .sys_aarch64_instrs_system_sysops
structure Fields where
  op1 : BitVec 3
  crn : BitVec 4
  crm : BitVec 4
  op2 : BitVec 3
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 := 6817#13 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2 +++ x.rt
def body (bti : Bool) (x : Fields) : Prog :=
  EodCases.eodW bti (sysSeq
    (.sys (.accessCheck 1#2 x.op1 x.crn x.crm x.op2 x.rt 0#1))
    (.sys (.instr 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat)))
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body form.seeIndex []
  reads := BtiStep.btiReads
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .sys]
  choices := []
  raises := false
  raiseKinds := []
  invisible := []
end Sys

namespace Sysl
abbrev form : Form := .sysl_aarch64_instrs_system_sysops
structure Fields where
  op1 : BitVec 3
  crn : BitVec 4
  crm : BitVec 4
  op2 : BitVec 3
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 := 6821#13 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2 +++ x.rt
def body (bti : Bool) (x : Fields) : Prog :=
  EodCases.eodW bti (sysSeq
    (.sys (.accessCheck 1#2 x.op1 x.crn x.crm x.op2 x.rt 1#1))
    (.sys (.instrR 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat)))
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body form.seeIndex []
  reads := BtiStep.btiReads
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .sys]
  choices := []
  raises := false
  raiseKinds := []
  invisible := []
end Sysl

namespace Sysp
abbrev form : Form := .sysp_aarch64_instrs_system_sysops_128
structure Fields where
  op1 : BitVec 3
  crn : BitVec 4
  crm : BitVec 4
  op2 : BitVec 3
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 := 6825#13 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2 +++ x.rt
def oddPair (rt : BitVec 5) : Bool := (rt.toNat % 2 == 1) && (rt != 31#5)
def pairReg (rt : BitVec 5) : Nat := if rt.toNat == 31 then 31 else rt.toNat + 1
def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_SYSINSTR128)
    (EodCases.eodW bti (if oddPair x.rt then undefinedExit else
      sysSeq (.sys (.accessCheck 1#2 x.op1 x.crn x.crm x.op2 x.rt 0#1))
        (.sys (.instr128 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat
          (pairReg x.rt)))))
    (EodCases.eodW bti undefinedExit)
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body form.seeIndex []
  reads := .field .FeatureImpl :: BtiStep.btiReads
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .sys, .sysInstr128]
  choices := []
  raises := true
  raiseKinds := [.undefined]
  invisible := []
end Sysp

namespace Mrs
abbrev form : Form := .mrs_aarch64_instrs_system_register_system
structure Fields where
  o0 : BitVec 1
  op1 : BitVec 3
  crn : BitVec 4
  crm : BitVec 4
  op2 : BitVec 3
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  3411#12 +++ x.o0 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2 +++ x.rt
def body (bti : Bool) (x : Fields) : Prog :=
  EodCases.eodW bti (sysSeq
    (.sys (.accessCheck (2#2 + BitVec.zeroExtend 2 x.o0) x.op1 x.crn x.crm x.op2 x.rt 1#1))
    (.sys (.read (2 + x.o0.toNat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat)))
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body form.seeIndex []
  reads := BtiStep.btiReads
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .sys]
  choices := []
  raises := false
  raiseKinds := []
  invisible := []
end Mrs

namespace Msr
abbrev form : Form := .msr_reg_aarch64_instrs_system_register_system
structure Fields where
  o0 : BitVec 1
  op1 : BitVec 3
  crn : BitVec 4
  crm : BitVec 4
  op2 : BitVec 3
  rt : BitVec 5
def encode (x : Fields) : BitVec 32 :=
  3409#12 +++ x.o0 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2 +++ x.rt
def body (bti : Bool) (x : Fields) : Prog :=
  EodCases.eodW bti (sysSeq
    (.sys (.accessCheck (2#2 + BitVec.zeroExtend 2 x.o0) x.op1 x.crn x.crm x.op2 x.rt 0#1))
    (.sys (.write (2 + x.o0.toNat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat)))
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body form.seeIndex []
  reads := BtiStep.btiReads
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .sys]
  choices := []
  raises := false
  raiseKinds := []
  invisible := []
end Msr


namespace MsrImmediate
abbrev form : Form := .msr_imm_aarch64_instrs_system_register_cpsr
structure RawFields where
  op1 : BitVec 3
  crm : BitVec 4
  op2 : BitVec 3
def rawEncode (x : RawFields) : BitVec 32 := 6816#13 +++ x.op1 +++ 4#4 +++ x.crm +++ x.op2 +++ 31#5
abbrev Fields := {x : RawFields // rawEncode x ≠ 0xD500405F#32 ∧ rawEncode x ≠ 0xD500401F#32}
def encode (x : Fields) : BitVec 32 := rawEncode x.val
def routingError (x : Fields) : Option String :=
  if x.val.op1 == 0#3 && x.val.op2 == 0#3 then some "CFINV"
  else if x.val.op1 == 0#3 && x.val.op2 == 1#3 then some "XAFLAG"
  else if x.val.op1 == 0#3 && x.val.op2 == 2#3 then some "AXFLAG"
  else none
def writePState (field : PSTATEField) (operand : BitVec 4) : Prog :=
  .call (fun _ => .sys (.writePState field operand)) (fun _ => .done)
def umaTrap (r : Regs) : Bool :=
  Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (Register.SCTLR_EL1.get r) 9 9) == 0#1
def trapThen (el : BitVec 2) (k : Prog) : Prog :=
  .call (fun _ => .exc (.systemAccessTrap el 24)) (fun _ => k)
def daifTrap (field : PSTATEField) (operand : BitVec 4) : Prog :=
  let k := writePState field operand
  SimdAccess.askEL2 fun el2 =>
    if el2 then SimdAccess.testRegs SimdAccess.hcrTge (trapThen EL2 k) (trapThen EL1 k)
    else trapThen EL1 k
def daif (field : PSTATEField) (operand : BitVec 4) : Prog :=
  let trap := daifTrap field operand
  SimdAccess.askHost fun host =>
    if host then trap else SimdAccess.testRegs umaTrap trap (writePState field operand)
def smeSelector (crm : BitVec 4) : BitVec 3 :=
  Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb crm 3 1)
def featureGate (feat : Feature) (field : PSTATEField) (crm : BitVec 4) : Prog :=
  SimdAccess.testRegs (fun r => featureAt r feat) (writePState field crm) undefinedExit
def selected (op2 : BitVec 3) (crm : BitVec 4) : Prog :=
  match op2 with
  | 1#3 => featureGate .FEAT_SSBS .PSTATEField_SSBS crm
  | 2#3 => featureGate .FEAT_DIT .PSTATEField_DIT crm
  | 3#3 =>
    if smeSelector crm == 1#3 then featureGate .FEAT_SME .PSTATEField_SVCRSM crm
    else if smeSelector crm == 2#3 then featureGate .FEAT_SME .PSTATEField_SVCRZA crm
    else if smeSelector crm == 3#3 then featureGate .FEAT_SME .PSTATEField_SVCRSMZA crm
    else undefinedExit
  | 4#3 => featureGate .FEAT_MTE .PSTATEField_TCO crm
  | 6#3 => daif .PSTATEField_DAIFSet crm
  | 7#3 => daif .PSTATEField_DAIFClr crm
  | _ => undefinedExit
def continuation (op1 op2 : BitVec 3) (crm : BitVec 4) : Prog :=
  .bump 4662 (if op1 = 3#3 then .bump 4663 (selected op2 crm) else undefinedExit)
def complete (x : Fields) : Prog :=
  .call (fun _ => .sys (.accessCheck 0#2 x.val.op1 4#4 x.val.crm x.val.op2 31#5 0#1))
    (fun _ => continuation x.val.op1 x.val.op2 x.val.crm)
def body (bti : Bool) (x : Fields) : Prog :=
  match routingError x with
  | some next => .raise (fun _ => .Error_See next)
  | none => EodCases.eodW bti (complete x)
def data : FormData form where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body form.seeIndex []
  reads := BtiStep.btiReads ++ SimdAccess.accessReads ++ [.bBitVec_64 .SCTLR_EL1]
  lawful := false
  writes := [.bInt .SEE]
  calls := [.branchTargetException, .sys, .systemAccessTrap]
  choices := []
  raises := true
  raiseKinds := [.undefined, .see]
  invisible := []
end MsrImmediate

end IsaWitness.Forms.System.Missing11
