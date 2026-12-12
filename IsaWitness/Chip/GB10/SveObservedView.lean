/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveReachObserved
public import IsaWitness.Chip.GB10.SveFetchSuccess
public import IsaWitness.Chip.GB10.SveReachFetch
import all IsaWitness.Chip.GB10.SveFetchBytes

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false

/-- The cycle observer agrees with the instruction word view for any
aligned non-interrupted fetch, independently of the instruction class. -/
public theorem sve_observed_view {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) {req : InterruptReq} {s0 s1 : State}
    (hdraws : cycleDraws s = .ok req s0) (hpend : TakePendingInterrupts req s0 = .ok false s1)
    (aligned : s.regs._PC.toNat % 4 = 0) (w : BitVec 32) :
    cycleA64Word s = some w ↔ fetchWord? s s.regs._PC = some w := by
  constructor
  · intro observed
    obtain ⟨_,_,_,reach⟩ := sve_observed_reach H observed
    exact (fetch_physical H reach).1
  · intro view
    obtain ⟨_,_,rf⟩ := sve_reach_fetch H hdraws hpend
    obtain ⟨_,_,reach⟩ := sve_fetch_success H rf aligned view
    exact sve_reach_observed H reach

end IsaWitness.Chip.GB10
