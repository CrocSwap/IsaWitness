/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull

/-!
# SvcDecode definitions (D1040 Phase 0 [F])

Definition-only module for `IsaWitness.Std.Exception.SvcDecode`: the cycle's pending-interrupt
and A64 SVC fetch prefix, used by `Release.Boundary.cycleSvcWord`.
-/

@[expose] public noncomputable section

namespace IsaWitness.Std.Exception.SvcDecode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

abbrev Machine := SequentialState Regs oracleChoiceSource

/-- Forces the six pending interrupt classes to be checked (`__TopLevel`). -/
def allPendingClasses (req : InterruptReq) : InterruptReq :=
  { req with
    take_SE := true
    take_vSE := true
    take_IRQ := true
    take_vIRQ := true
    take_FIQ := true
    take_vFIQ := true }

/-- The cycle prefix that reaches the pending-interrupt check. -/
def ReachesPending (afterSee pending : Machine) (req : InterruptReq) : Prop :=
  ∃ (discarded : Bool) (afterChoice afterHalt : Machine),
    (undefined_bool_at (.site 7639) () : SailM Bool) afterSee = .ok discarded afterChoice ∧
    Halted () afterChoice = .ok false afterHalt ∧
    undefined_InterruptReq (.site 7640) () afterHalt = .ok req pending

/-- The cycle's pending-interrupt check returned `false`. -/
def InstructionPathAt (afterSee : Machine) : Prop :=
  ∃ (pending checked : Machine) (request : InterruptReq),
    ReachesPending afterSee pending request ∧
    TakePendingInterrupts (allPendingClasses request) pending = .ok false checked

/-- A64 SVC encoding: `1101 0100 000 imm16 000 01`. -/
def IsSvcWord (w : BitVec 32) : Bool := (w &&& 0xffe0001f#32) == 0xd4000001#32

/-- The cycle's fetch prefix from the instruction path's `checked` machine. -/
def svcFetchRun : SailM (Option (__InstrEnc × BitVec 32)) := do
  let _enc ← undefined___InstrEnc (.site 7637) ()
  let _instr ← undefined_bitvector_at (.site 7638) 32
  let w__0 ← EDSCR_read ()
  EDSCR_write (_update_EDSCR_Type_PipeAdv w__0 1#1)
  let w__1 ← readReg Register.EDESR
  if (!IsZero w__1) = true then pure none else do
    let w__4 ← do
      let w__2 ← readReg Register.PSTATE
      let __do_lift ← pure (w__2.nRW == 1#1)
      if __do_lift = true then do
        let w__3 ← readReg Register.PSTATE
        pure (w__3.T == 1#1)
      else pure false
    writeReg Register.ShouldAdvanceIT w__4
    writeReg Register.ShouldAdvanceSS true
    let pc ← ThisInstrAddr 64
    let w__5 ← __FetchInstr pc
    pure (some w__5)

/-- The A64 word this cycle fetched, computed from `afterSee`. -/
def cycleA64Word (afterSee : Machine) : Option (BitVec 32) :=
  match (undefined_bool_at (.site 7639) () : SailM Bool) afterSee with
  | .ok _ afterChoice =>
    match Halted () afterChoice with
    | .ok false afterHalt =>
      match undefined_InterruptReq (.site 7640) () afterHalt with
      | .ok request pending =>
        match TakePendingInterrupts (allPendingClasses request) pending with
        | .ok false checked =>
          match svcFetchRun checked with
          | .ok (some (.__A64, w)) _ => some w
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- This cycle fetched the A64 SVC word `word`. -/
def SvcWordAt (afterSee : Machine) (word : BitVec 32) : Prop :=
  cycleA64Word afterSee = some word ∧ IsSvcWord word = true

end IsaWitness.Std.Exception.SvcDecode
