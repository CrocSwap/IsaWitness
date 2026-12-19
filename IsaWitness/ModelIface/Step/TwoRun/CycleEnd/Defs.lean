/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- `AArch32_ITAdvance` as a register function. -/
noncomputable def itAdv (r : Regs) : Regs :=
  if Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb r.PSTATE.IT 2 0) == 0b000#3 then
    { r with PSTATE := { r.PSTATE with IT := 0b00000000#8 } }
  else
    let it := Sail.BitVec.updateSubrange r.PSTATE.IT 4 0
      ((Sail.BitVec.extractLsb r.PSTATE.IT 4 0) <<< 1)
    { r with PSTATE := { r.PSTATE with IT := it } }

/-- Step 1 of `endCoreFn`: clear `InGuardedPage`. -/
noncomputable def endIGPf (r : Regs) : Regs := Register.InGuardedPage.set false r

/-- Step 2 of `endCoreFn`: `PSTATE.BTYPE := BTypeNext` unless ERET, then `BTypeNext := 0`. -/
noncomputable def endBTf (r : Regs) : Regs :=
  let eret := Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb
    (Register.__ThisInstr.get r) 31 12) == 0b11010110100111110000#20
  let r2 := if !eret then { r with PSTATE := { r.PSTATE with BTYPE := r.BTypeNext } } else r
  { r2 with BTypeNext := 0b00#2 }

/-- Step 3 of `endCoreFn`: advance `_PC` by the instruction length unless a branch was taken. -/
noncomputable def endPCf (r : Regs) : Regs :=
  if !(Register.__BranchTaken.get r) then
    let pc := Sail.BitVec.extractLsb (BitVec.addInt r._PC
      (fdiv_int (if Register.__ThisInstrEnc.get r == __InstrEnc.__T16 then 16 else 32) 8)) 63 0
    { r with _PC := pc }
  else r

/-- Step 4 of `endCoreFn`: the IT advance. -/
noncomputable def endITf (r : Regs) : Regs :=
  if Register.ShouldAdvanceIT.get r then itAdv r else r

/-- `userEndCore` as a register function (`userEndCore_run'`). -/
noncomputable def endCoreFn (r : Regs) : Regs :=
  let r1 := Register.InGuardedPage.set false r
  let eret := Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb
    (Register.__ThisInstr.get r1) 31 12) == 0b11010110100111110000#20
  let r2 := if !eret then { r1 with PSTATE := { r1.PSTATE with BTYPE := r1.BTypeNext } } else r1
  let r3 := { r2 with BTypeNext := 0b00#2 }
  let r4 := if !(Register.__BranchTaken.get r3) then
      let pc := Sail.BitVec.extractLsb (BitVec.addInt r3._PC
        (fdiv_int (if Register.__ThisInstrEnc.get r3 == __InstrEnc.__T16 then 16 else 32) 8)) 63 0
      { r3 with _PC := pc }
    else r3
  if Register.ShouldAdvanceIT.get r4 then itAdv r4 else r4

/-- What `userEndCore` writes. -/
def endFp : Footprint :=
  [.bBool .InGuardedPage, .pstate .BTYPE, .pstate .IT, .field .BTypeNext, .field ._PC]

/-- Every state component but the registers and `choiceOcc`. -/
noncomputable def nonOcc (s : State) := (s.mem, s.tags, s.events, s.choiceState)

/-- What `userEndCore` reads. -/
def endReads : List Loc :=
  [.bBitVec_32 .__ThisInstr, .field .BTypeNext, .pstate .BTYPE, .pstate .IT, .field .__BranchTaken,
    .field ._PC, .field .__ThisInstrEnc, .field .ShouldAdvanceIT]

end IsaWitness.ModelIface.Step.TwoRun
