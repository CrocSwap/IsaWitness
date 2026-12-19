/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.TwoRun.TpiPoll
set_option autoImplicit false

/-- Prefix of `TakePendingInterrupts req` at EL0 AArch64 up to the pending-interrupt check. -/
noncomputable def tpiPoll64 (req : InterruptReq) :
    SailM (Bool × Bool × Bool × Bool × Bool × Bool) := do
  let _ ← (do let l ← occLabel 2871; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2872; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2873; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2874; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2875; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2876; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2877; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2878; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2879; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2880; undefined_bool_at l ())
  let _ ← UsingAArch32 ()
  let w__3 ← readReg Register.PSTATE
  let w__4 ← readReg Register.PSTATE
  let w__5 ← readReg Register.PSTATE
  let (vSE, vIRQ, vFIQ) ← AArch64_PendingUnmaskedVirtualInterrupts (w__3.A +++ (w__4.I +++ w__5.F))
  let w__7 ← readReg Register.PSTATE
  let w__8 ← readReg Register.PSTATE
  let w__9 ← readReg Register.PSTATE
  let (SE, IRQ, FIQ) ← AArch64_PendingUnmaskedPhysicalInterrupts (w__7.A +++ (w__8.I +++ w__9.F))
  let SE := if !req.take_SE then false else SE
  let vSE := if !req.take_vSE then false else vSE
  let IRQ := if !req.take_IRQ then false else IRQ
  let vIRQ := if !req.take_vIRQ then false else vIRQ
  let FIQ := if !req.take_FIQ then false else FIQ
  let vFIQ := if !req.take_vFIQ then false else vFIQ
  pure (FIQ, IRQ, SE, vFIQ, vIRQ, vSE)

end IsaWitness.ModelIface.Step.TwoRun.TpiPoll
