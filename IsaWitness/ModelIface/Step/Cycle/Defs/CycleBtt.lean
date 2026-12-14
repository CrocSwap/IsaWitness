/- BttPreserved B1: cycle pieces with the premise-gated calls cut out
    (roots for source_projection_frame). -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleStmt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open IsaWitness.Std.UserView.StepInt

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
noncomputable section
variable {real : Type} [SailReal real]

/-- userPrefix without the EDESR-gated debug catch (skipped under EdesrZero). -/
def userPrefixCore : SailM (__InstrEnc × BitVec 32) := do
  let enc ← (( do (undefined___InstrEnc (.site 7637) ()) ) : SailM __InstrEnc )
  let instr ← (( do (undefined_bitvector_at (.site 7638) 32) ) : SailM (BitVec 32) )
  let w__0 ← (( do (EDSCR_read ()) ) : SailM (BitVec 32) )
  (EDSCR_write (_update_EDSCR_Type_PipeAdv w__0 1#1))
  let _ ← (( do readReg Register.EDESR ) : SailM (BitVec 32) )
  pure (enc, instr)

/-- userEnd between SPEPostExecution and SSAdvance. -/
def userEndCore : SailM Unit := do
  writeReg Register.InGuardedPage false
  let w__8 ← (( do (AArch64_ExecutingERETInstr ()) ) : SailM Bool )
  if ((! w__8) : Bool)
  then
    (do
      let w__9 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      let w__10 ← (( do readReg Register.BTypeNext ) : SailM (BitVec 2) )
      writeReg Register.PSTATE { w__9 with BTYPE := w__10 })
  else (pure (()))
  writeReg Register.BTypeNext 0b00#2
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
  let _ ← (( do readReg Register.ShouldAdvanceSS ) : SailM Bool )
  pure ()


/-- userPrefix before the EDESR read: draws and the EDSCR PipeAdv write. -/
def userPrefixA : SailM (__InstrEnc × BitVec 32) := do
  let enc ← (( do (undefined___InstrEnc (.site 7637) ()) ) : SailM __InstrEnc )
  let instr ← (( do (undefined_bitvector_at (.site 7638) 32) ) : SailM (BitVec 32) )
  let w__0 ← (( do (EDSCR_read ()) ) : SailM (BitVec 32) )
  (EDSCR_write (_update_EDSCR_Type_PipeAdv w__0 1#1))
  pure (enc, instr)

/-- userEnd after SPEPostExecution. -/
def userEndTail : SailM Unit := do
  writeReg Register.InGuardedPage false
  let w__8 ← (( do (AArch64_ExecutingERETInstr ()) ) : SailM Bool )
  if ((! w__8) : Bool)
  then
    (do
      let w__9 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      let w__10 ← (( do readReg Register.BTypeNext ) : SailM (BitVec 2) )
      writeReg Register.PSTATE { w__9 with BTYPE := w__10 })
  else (pure (()))
  writeReg Register.BTypeNext 0b00#2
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

end
end IsaWitness.Std.UserView
