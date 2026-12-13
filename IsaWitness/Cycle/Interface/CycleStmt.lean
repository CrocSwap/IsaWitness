/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Arch.Interface.Exception.EntryLiveness

@[expose] public noncomputable section

/-! # Cycle.CycleStmt: foundational (statements only). The UserView cycle vocabulary from the signed
vocabulary, verbatim (v10 `UserView.Cycle.Internal.{CycleAssembly, CycleStmt}`,
`UserView.Entry.Internal.{CycleEntryNoME, CycleInterruptNoME}`), carried by Cycle until UserView
[F] owns it (SPRINT-90 fallback). -/

set_option autoImplicit false

open IsaWitness.Std
open IsaWitness.ModelIface.Model IsaWitness.ModelIface.Model.Register IsaWitness.Std.Regime
    IsaWitness.Std.Exception

-- source: IsaWitness/Std/UserView/Cycle/Internal/CycleAssembly.lean (signed vocabulary)
namespace IsaWitness.Std.UserView

/-- The non-secure configuration selected by the supported fetch scope. -/
def NonSecureCycle (r : Regs) : Prop :=
  featureAt r .FEAT_RME = false ∧ haveEL r EL3 = true ∧
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) = 1#1

end IsaWitness.Std.UserView

-- source: IsaWitness/Std/UserView/Cycle/Internal/CycleStmt.lean (signed vocabulary)
namespace IsaWitness.Std.UserView

/-- The branch type of the last cycle is not `RESET` (`__TopLevel` would run `CheckResetCatch`). -/
def BttNotReset (r : Regs) : Prop := r.Branchtypetaken ≠ BranchType.BranchType_RESET

/-- `__TopLevel` before its catch, on a state that is not halted: the draws at sites 7639 / 7640 and
`Halted` (evaluated; `false` under `Debug.Off`), and the interrupt request it builds. -/
def cycleDraws : SailM InterruptReq := do
  let _ ← (( do (undefined_bool_at (.site 7639) ()) ) : SailM Bool )
  let _ ← (( do (Halted ()) ) : SailM Bool )
  let interrupt_req ← (( do (undefined_InterruptReq (.site 7640) ()) ) : SailM InterruptReq )
  let interrupt_req : InterruptReq := { interrupt_req with take_SE := true }
  let interrupt_req : InterruptReq := { interrupt_req with take_vSE := true }
  let interrupt_req : InterruptReq := { interrupt_req with take_IRQ := true }
  let interrupt_req : InterruptReq := { interrupt_req with take_vIRQ := true }
  let interrupt_req : InterruptReq := { interrupt_req with take_FIQ := true }
  let interrupt_req : InterruptReq := { interrupt_req with take_vFIQ := true }
  pure interrupt_req

/-- `__InstructionExecute` before its catch: the draws at 7637 / 7638, `EDSCR.PipeAdv`, the `EDESR`
check (`EdesrZero`: skipped). Returns the drawn encoding and word, which the model's handler
closes over (the fetched ones are local to the catch body). -/
def userPrefix : SailM (__InstrEnc × BitVec 32) := do
  let enc ← (( do (undefined___InstrEnc (.site 7637) ()) ) : SailM __InstrEnc )
  let instr ← (( do (undefined_bitvector_at (.site 7638) 32) ) : SailM (BitVec 32) )
  let w__0 ← (( do (EDSCR_read ()) ) : SailM (BitVec 32) )
  (EDSCR_write (_update_EDSCR_Type_PipeAdv w__0 1#1))
  let w__1 ← (( do readReg EDESR ) : SailM (BitVec 32) )
  if ((! (IsZero w__1)) : Bool)
  then
    (do
      (CheckPendingOSUnlockCatch ())
      (CheckPendingResetCatch ())
      (CheckPendingExceptionCatch true))
  else (pure (()))
  pure (enc, instr)

/-- Inside `__InstructionExecute`'s catch, before the fetch: `ShouldAdvanceIT` / `ShouldAdvanceSS`;
returns the fetch address `ThisInstrAddr 64`. -/
def userFetchAddr : SailM (BitVec 64) := do
  let w__4 ← (( do
    if ((← do
         let w__2 ← (( do readReg PSTATE ) : SailM ProcState )
         (pure (((w__2.nRW == 1#1) : Bool)))) : Bool)
    then
      (do
        let w__3 ← (( do readReg PSTATE ) : SailM ProcState )
        (pure (((w__3.T == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  writeReg ShouldAdvanceIT w__4
  writeReg ShouldAdvanceSS true
  (ThisInstrAddr 64)

/-- `__InstructionExecute` between the fetch and `__DecodeExecute`: emulator-termination check, the
speculative PMU event, `__BranchTaken` / `__ExclusiveMonitorSet` reset, the instruction details,
`SPEPreExecution`. -/
def userMid (enc : __InstrEnc) (instr : BitVec 32) : SailM Unit := do
  (__CheckForEmulatorTermination enc instr)
  (PMUEvent PMU_EVENT_INST_SPEC)
  writeReg __BranchTaken false
  writeReg __ExclusiveMonitorSet false
  let w__6 ← (( do (__DefaultCond enc) ) : SailM (BitVec 4) )
  (__SetThisInstrDetails enc instr w__6)
  (SPEPreExecution ())

/-- `__InstructionExecute`'s exception handler (literal). -/
def execHandler (enc : __InstrEnc) (instr : BitVec 32) (e : exception) : SailM Unit := do
  if ((((IsSEE e) || (IsUNDEFINED e)) || (IsUNPREDICTABLE e)) : Bool)
  then
    (do
      let w__7 ← (( do (UsingAArch32 ()) ) : SailM Bool )
      if (w__7 : Bool)
      then
        (do
          match enc with
          | .__A32 => (UnallocatedA32_Instruction instr)
          | .__T16 => (UnallocatedT32_16_Instruction (Sail.BitVec.extractLsb instr 15 0))
          | .__T32 => (UnallocatedT32_32_Instruction instr)
          | _ => (Unreachable ()))
      else (AArch64_UndefinedFault ()))
  else
    (do
      if ((IsExceptionTaken e) : Bool)
      then (pure (()))
      else sailThrow (e))

/-- The cycle end of `__InstructionExecute`, after its catch. -/
def userEnd : SailM Unit := do
  (SPEPostExecution ())
  writeReg InGuardedPage false
  let w__8 ← (( do (AArch64_ExecutingERETInstr ()) ) : SailM Bool )
  if ((! w__8) : Bool)
  then
    (do
      let w__9 ← (( do readReg PSTATE ) : SailM ProcState )
      let w__10 ← (( do readReg BTypeNext ) : SailM (BitVec 2) )
      writeReg PSTATE { w__9 with BTYPE := w__10 })
  else (pure (()))
  writeReg BTypeNext 0b00#2
  let w__11 ← (( do readReg __BranchTaken ) : SailM Bool )
  if ((! w__11) : Bool)
  then
    (do
      let w__12 ← (( do readReg _PC ) : SailM (BitVec 64) )
      let w__13 ← (( do (ThisInstrLength ()) ) : SailM Int )
      writeReg _PC (Sail.BitVec.extractLsb (BitVec.addInt w__12 (fdiv_int w__13 8)) 63 0))
  else (pure (()))
  let w__14 ← (( do readReg ShouldAdvanceIT ) : SailM Bool )
  if (w__14 : Bool) then (AArch32_ITAdvance ()) else (pure (()))
  let w__15 ← (( do readReg ShouldAdvanceSS ) : SailM Bool )
  if (w__15 : Bool) then (SSAdvance ()) else (pure (()))

end IsaWitness.Std.UserView

-- source: IsaWitness/Std/UserView/Entry/Internal/CycleEntryNoME.lean (signed vocabulary)
namespace IsaWitness.Std.UserView

/-- Execution controls needed by synchronous exception entry and the instruction-fetch abort route.
-/
def CycleSynchronousEntryConfig (r : Regs) : Prop :=
  EntryLivenessConfig r ∧ featureAt r .FEAT_TME = false ∧ featureAt r .FEAT_NV2 = false

end IsaWitness.Std.UserView

-- source: IsaWitness/Std/UserView/Entry/Internal/CycleInterruptNoME.lean (signed vocabulary)
namespace IsaWitness.Std.UserView

/-- Feature configuration used by the EL0 pending-interrupt poll and its selected entry. -/
def CycleInterruptEntryConfig (r : Regs) : Prop :=
  EntryLivenessConfig r ∧ featureAt r .FEAT_NMI = false ∧
    featureAt r .FEAT_TME = false ∧ featureAt r .FEAT_RAS = true

end IsaWitness.Std.UserView
