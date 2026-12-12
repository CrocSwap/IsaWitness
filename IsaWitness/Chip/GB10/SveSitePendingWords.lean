/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSitePending
import all IsaWitness.Chip.GB10.SveSitePending
import all IsaWitness.Chip.GB10.SveSiteImage
import all IsaWitness.Chip.GB10.CycleEventsSat
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace SveSiteExample
private noncomputable def poll (w : BitVec 32) := CycleEventsSat.pendCheck (pending w)

private theorem interrupted0 : poll 0x0420e3e6#32 = false := by decide +kernel

private theorem interrupted1 : poll 0x25221fe0 = false := by decide +kernel

private theorem interrupted2 : poll 0x25221cc1 = false := by decide +kernel

private theorem interrupted3 : poll 0xa400a020 = false := by decide +kernel

private theorem interrupted4 : poll 0xa401a421 = false := by decide +kernel

private theorem interrupted5 : poll 0xe400e000 = false := by decide +kernel


private theorem interrupted6 : poll 0xe401e401 = false := by decide +kernel

private theorem irq_not_quiet (w : BitVec 32)
    (word : w ∈ [0x0420e3e6,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401]) :
    CycleEventsSat.pendCheck (pending w) = false := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at word
  rcases word with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact interrupted0
  · exact interrupted1
  · exact interrupted2
  · exact interrupted3
  · exact interrupted4
  · exact interrupted5
  · exact interrupted6

public theorem irq_poll_not_false (w : BitVec 32)
    (word : w ∈ [0x0420e3e6,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401])
    {req : InterruptReq} {t : State}
    (draw : cycleDraws (pending w) = .ok req (pending w)) :
    TakePendingInterrupts req (pending w) ≠ .ok false t := by
  intro skip
  have n := irq_not_quiet w word
  unfold CycleEventsSat.pendCheck at n
  simp only [draw,skip,Bool.true_eq_false] at n

end SveSiteExample
end IsaWitness.Chip.GB10
