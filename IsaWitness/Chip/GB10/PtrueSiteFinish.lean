/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.PtrueResult
import all IsaWitness.Std.Forms.Sve.Write.Predicate

namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Forms.Sve.Ptrue
set_option autoImplicit false
set_option maxHeartbeats 300000

private theorem pzero (r : Regs) :
    (Forms.Sve.Write.updateP 0 0x101#256 r)._P[0] = 0x101#256 := by
  simp [Forms.Sve.Write.updateP]

public theorem ptrue_site_finish (a : State) (old : a.regs._P[0] = 1#256) :
    ∃ t, (finish 0 128 64 31).run a = .ok () t ∧ t.regs._P[0] = 0x101#256 := by
  obtain ⟨t,z,result,regs⟩ := PtrueRegistry.finish_ok a
  refine ⟨t,result,?_⟩
  have v : Forms.Sve.Write.predicateValue 1#256 0x101#16 z = 0x101#256 := by
    cases z <;> decide +kernel
  rw [regs,old,v]
  exact pzero a.regs
end IsaWitness.Chip.GB10
