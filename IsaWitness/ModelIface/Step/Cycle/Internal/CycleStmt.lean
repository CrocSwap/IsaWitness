/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.Fetch
public import IsaWitness.Base.Interface.ReadinessCycle
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# Cycle factoring (statements, v3)

Statement layer. One Sail step `__TopLevel ()` (model/ArmFull/Fn/M1554.lean:362) on a state that is
    not halted
factors as follows
    (each piece a literal copy of the model's code; the equivalences are the theorems here):

* `StepInt.CycleSplit`: `StepInt.cycleDraws`
    (the draws at sites 7639 / 7640 and `Halted`, outside any catch, as in the model),
  then, under `StepInt.topHandler`, `TakePendingInterrupts`: `true` is the interrupt branch
      (L6 consumes it as an interrupt
  visit; OPEN, owner exception library / surge: from EL0 its run is the entry of `IrqEntryV2` or the
      FIQ / SError
  analogues); `false` runs the `Branchtypetaken = RESET` check (literal; skipped under
      `BttNotReset`) and
  `__InstructionExecute ()`.
* `UserStep`: `__InstructionExecute ()` is `StepInt.userPrefix` (draws, `EDSCR`, `EDESR`),
  then under
    `StepInt.execHandler`:
  `StepInt.userFetchAddr`, `__FetchInstr` (hw-1 `FetchProducer`), `StepInt.userMid`,
  `__DecodeExecute enc instr`,
      the
  retired-instruction PMU event;
  then `StepInt.userEnd`
      (the cycle end: `SPEPostExecution`, `InGuardedPage`, `BTYPE`, `BTypeNext`, `_PC`, `ITAdvance`,
  `SSAdvance`). No premise: this is the model's own sequencing, named.
* `DecodeExecuteA64`: when not halted, `__DecodeExecute .__A64 w` is `decodeRun w`: the form's
    `__DecodeA64` at
  `PC.toNat`; on `SEE` the model's retry (`ExecuteA64`, literal).
* `BttPreserved` (OPEN, owner burn-4): every step from a ready state keeps `Branchtypetaken ≠
    RESET`.

Every equation is on the whole result, error results included.

Readiness: `Debug.Off s` (burn-5; its `noHalt.edscr` gives `Halted () = false`), `Debug.UserCtx s`
    (burn-5:
EL0, nRW = 0, no AArch32 above, security encoding valid; for the OFF frames),
`CycleReady s.regs` (math-1 v2.5b: emulator termination off, `EDESR = 0`), `BttNotReset s.regs`
    (initial fact:
CertiFFI `ExecEntryContract.btt_not_reset`; preserved by `BttPreserved`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std
open ArmFull.Register
set_option autoImplicit false
noncomputable section
variable {real : Type} [SailReal real]

/-! ## Readiness -/

/-- `__TopLevel` before its catch, on a state that is not halted: the draws at sites 7639 / 7640 and
    `Halted`
(evaluated; `false` under `Debug.Off`), and the interrupt request it builds. -/
def StepInt.cycleDraws : SailM InterruptReq := do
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

/-- `__TopLevel`'s exception handler (SError entry; `ExceptionTaken` is a normal end). -/
def StepInt.topHandler (e : exception) : SailM Unit :=
  match e with
  | .Error_SError iesb_req =>
    (do
      let w__2 ← (( do (UsingAArch32 ()) ) : SailM Bool )
      if (w__2 : Bool)
      then (AArch32_TakePhysicalSErrorException iesb_req)
      else (AArch64_TakePhysicalSErrorException iesb_req))
  | .Error_ExceptionTaken () => (pure (()))
  | e => sailThrow (e)

/-- `__InstructionExecute` before its catch: the draws at 7637 / 7638, `EDSCR.PipeAdv`, the `EDESR`
    check
(`EdesrZero`: skipped). Returns the drawn encoding and word, which the model's handler closes over
    (the fetched
ones are local to the catch body). -/
def StepInt.userPrefix : SailM (__InstrEnc × BitVec 32) := do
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
    returns the
fetch address `ThisInstrAddr 64`. -/
def StepInt.userFetchAddr : SailM (BitVec 64) := do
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
    speculative
PMU event, `__BranchTaken` / `__ExclusiveMonitorSet` reset, the instruction details,
    `SPEPreExecution`. -/
def StepInt.userMid (enc : __InstrEnc) (instr : BitVec 32) : SailM Unit := do
  (__CheckForEmulatorTermination enc instr)
  (PMUEvent PMU_EVENT_INST_SPEC)
  writeReg __BranchTaken false
  writeReg __ExclusiveMonitorSet false
  let w__6 ← (( do (__DefaultCond enc) ) : SailM (BitVec 4) )
  (__SetThisInstrDetails enc instr w__6)
  (SPEPreExecution ())

/-- `__InstructionExecute`'s exception handler (literal). -/
def StepInt.execHandler (enc : __InstrEnc) (instr : BitVec 32) (e : exception) : SailM Unit := do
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
def StepInt.userEnd : SailM Unit := do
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

/-- The decode-execute of a fetched A64 word, as `__DecodeExecute .__A64` runs it when not halted:
    the form's
`__DecodeA64` at `PC.toNat`; on `SEE` the model's own retry
    (`ExecuteA64`, which re-checks `Halted`). -/
def decodeRun (instr : BitVec 32) : SailM Unit :=
  sailTryCatch
    (do let pc ← (( do readReg _PC ) : SailM (BitVec 64) ); (__DecodeA64 (BitVec.toNat pc) instr))
    (fun e => if ((IsSEE e) : Bool) then (ExecuteA64 instr) else sailThrow e)

/-! ## The factoring (statements) -/

/-- **Cycle split** (statement). On a state that is not halted, the step is `StepInt.cycleDraws`,
  then under
    `StepInt.topHandler`
the interrupt decision; with no interrupt, the literal `RESET` check and `__InstructionExecute`. -/
def StepInt.CycleSplit : Prop :=
  ∀ (real : Type) [SailReal real] (s : State), Debug.Off s →
    (__TopLevel (real := real) () : SailM Unit) s =
      (do
        let req ← StepInt.cycleDraws
        sailTryCatch (do
            let taken ← (TakePendingInterrupts req)
            if (! taken : Bool)
            then
              (do
                let w__1 ← (( do readReg Branchtypetaken ) : SailM BranchType )
                if ((BEq.beq w__1 BranchType.BranchType_RESET) : Bool)
                then
                  (do
                    (CheckResetCatch ())
                    writeReg Branchtypetaken BranchType.BranchType_UNKNOWN)
                else (pure (()))
                (__InstructionExecute (real := real) ()))
            else (pure (())))
          StepInt.topHandler) s

/-- **User step** (statement): the model's own sequencing of `__InstructionExecute`, named. The
    fetch (and its
faults) is inside the catch. -/
def UserStep : Prop :=
  ∀ (real : Type) [SailReal real],
    (__InstructionExecute (real := real) () : SailM Unit) =
      (do
        let drawn ← StepInt.userPrefix
        sailTryCatch (do
            let pc ← StepInt.userFetchAddr
            let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
            (StepInt.userMid fetched.1 fetched.2)
            (__DecodeExecute (real := real) fetched.1 fetched.2)
            (PMUEvent PMU_EVENT_INST_RETIRED))
          (StepInt.execHandler drawn.1 drawn.2)
        StepInt.userEnd)

/-- **A64 decode-execute** (statement): when not halted, `__DecodeExecute .__A64 w` is `decodeRun
    w`. -/
def DecodeExecuteA64 : Prop :=
  ∀ (real : Type) [SailReal real] (w : BitVec 32) (s : State), haltedAt s.regs = false →
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = (decodeRun (real := real) w) s

/-- **Branch-type preservation** (statement, OPEN, owner burn-4): a step from a ready state ends
    with
`Branchtypetaken ≠ RESET` (successful or not).

Census (model at main, `__TopLevel` call cone, 14905 functions): `Branchtypetaken` is written by
    `Hint_Branch` (via
`BranchTo` / `BranchToAddr`), by `initialize_registers_2` (not in the cone) and by `__TopLevel`'s
own RESET check
(`UNKNOWN`). Literal branch types passed in the cone: ERET, DIR, TMFAIL, and RESET only in
    `AArch64_TakeReset` /
`AArch32_TakeReset`, reached through `TakeReset` from (a) the tail of `AArch64_SysRegWrite`
    (an `RMR_EL1/2/3` write
with RR set; at EL0 the concrete handlers `RMR_EL1/EL3_SysRegWrite_*` (M0173:346/364) throw
    `Error_Undefined` and
`RMR_EL2_SysRegWrite_*` (M0524:519) traps or throws, before the tail; `AArch64_CheckSystemAccess` is
    only the TME
check (burn-3, `SysTable.checkSystemAccess_off`)), (b) `AArch32_SysRegWrite` (A32 encodings
    only), (c) `__InitSystem`.
Non-literal call sites: the A64 unconditional branch forms (type from the decoded fields),
    `BranchWritePC` /
`BXWritePC` (A32), `AArch64_TakeException` and the AArch32 mode entries.
Sub-obligations: (O1) the A64 branch forms pass only non-RESET types: census done
    (M1485: B/BL pass DIR/DIRCALL;
BR/BLR/RET forms pass INDIR/INDCALL/RET or throw `Error_Undefined`; the earlier
    `undefined_BranchType` draw is
shadowed before
    use); `AArch64_TakeException` and the AArch32 mode entries pass `EXCEPTION`; proof route: a
`source_projection_frame` (all results) on `Branchtypetaken` with `Hint_Branch` as a value-checked
    hook; (O2) at EL0 AArch64 no
path reaches `TakeReset`
    (the RMR handlers throw before `AArch64_SysRegWrite`'s tail; A32 decode unreachable for
`.__A64`). -/
def BttPreserved : Prop :=
  ∀ (real : Type) [SailReal real] (s : State), StepReady s →
    match (__TopLevel (real := real) () : SailM Unit) s with
    | .ok _ t => BttNotReset t.regs
    | .error _ t => BttNotReset t.regs

end
end IsaWitness.Std.UserView
