/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.CycleStmt

/-!
# `Release.BtypeNext.Defs`: the cycle pieces for `BTypeNext = 0` after a Sail cycle (D1960)

Definitions only: `userEnd` cut at its `BTypeNext := 0` write (`endPre`, `endPost`).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Release.BtypeNext
set_option autoImplicit false

/-- The projection `BTypeNext`. -/
def btnP (s : State) : BitVec 2 := s.regs.BTypeNext

/-- `userEnd` before its `BTypeNext := 0` write. -/
def endPre : SailM Unit := do
  (SPEPostExecution ())
  writeReg Register.InGuardedPage false
  let w__8 ← (( do (AArch64_ExecutingERETInstr ()) ) : SailM Bool )
  if ((! w__8) : Bool)
  then
    (do
      let w__9 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      let w__10 ← (( do readReg Register.BTypeNext ) : SailM (BitVec 2) )
      writeReg Register.PSTATE { w__9 with BTYPE := w__10 })
  else (pure (()))

/-- `userEnd` after its `BTypeNext := 0` write. -/
def endPost : SailM Unit := do
  let w__11 ← (( do readReg Register.__BranchTaken ) : SailM Bool )
  if ((! w__11) : Bool)
  then
    (do
      let w__12 ← (( do readReg Register._PC ) : SailM (BitVec 64) )
      let w__13 ← (( do (ThisInstrLength ()) ) : SailM Int )
      writeReg Register._PC (Sail.BitVec.extractLsb (BitVec.addInt w__12 (fdiv_int w__13 8)) 63 0))
  else (pure (()))
  let w__14 ← (( do readReg Register.ShouldAdvanceIT ) : SailM Bool )
  if (w__14 : Bool) then (AArch32_ITAdvance ()) else (pure (()))
  let w__15 ← (( do readReg Register.ShouldAdvanceSS ) : SailM Bool )
  if (w__15 : Bool) then (SSAdvance ()) else (pure (()))

end IsaWitness.Release.BtypeNext
