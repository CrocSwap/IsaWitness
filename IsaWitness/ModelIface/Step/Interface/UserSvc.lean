/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.SvcDecode
public import IsaWitness.Cycle.Interface.CycleStmt

@[expose] public noncomputable section

/-! # User Lane L1 Step Interface: SVC cycle word observer facts -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.UserSvc
set_option autoImplicit false

class Facts : Prop where
  cycleA64Word_interrupt : ∀ {s p t : State} {req : InterruptReq},
    cycleDraws s = .ok req p →
    TakePendingInterrupts req p = .ok true t →
    Exception.SvcDecode.cycleA64Word s = none
  s1_regs_eq_of_takePending : ∀ {s s0 s1 : State} {req : InterruptReq},
    s.regs.PSTATE.nRW = 0#1 →
    cycleDraws s = .ok req s0 →
    TakePendingInterrupts req s0 = .ok false s1 →
    s1.regs = s.regs
  cycleA64Word_fetch_parts : ∀ {s s0 s1 s3 x : State} {req : InterruptReq}
      {drawn : __InstrEnc × BitVec 32} {w : BitVec 32},
    cycleDraws s = .ok req s0 →
    TakePendingInterrupts req s0 = .ok false s1 →
    userPrefix s1 = .ok drawn s3 →
    userFetchAddr s3 = .ok s.regs._PC x →
    Exception.SvcDecode.cycleA64Word s = some w →
    ∃ t, __FetchInstr s.regs._PC x = .ok (.__A64, w) t

end IsaWitness.ModelIface.Step.UserSvc
