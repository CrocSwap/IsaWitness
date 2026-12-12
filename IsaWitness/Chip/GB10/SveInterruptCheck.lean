/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.CycleEventsSat
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace SveWordExample

public noncomputable def irqState : State :=
  let s := st 0x0420e3e6#32
  { s with regs := Register.__GIC_Pending.set (some (default : InterruptID)) s.regs }

private theorem irq_not_quiet : CycleEventsSat.pendCheck irqState = false := by decide +kernel

public theorem irq_poll_not_false {req : InterruptReq} {t : State}
    (draw : cycleDraws irqState = .ok req irqState) :
    TakePendingInterrupts req irqState ≠ .ok false t := by
  intro skip
  have n := irq_not_quiet
  unfold CycleEventsSat.pendCheck at n
  simp only [draw,skip,Bool.true_eq_false] at n

end SveWordExample
end IsaWitness.Chip.GB10
