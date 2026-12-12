/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloResult
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.WhileloProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Chip.GB10.WhileloRegistryGate

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.WhileloRegistry
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

private def row : Pattern model := ⟨whileloKey,whilelo⟩
private theorem row_mem : row ∈ patterns := by simp [patterns,row]
private theorem row_active : row.active 0x25e01fe0#32 (-1) := ⟨of_decide_eq_true rfl,by
  change 0x25e01fe0#32 &&& whilelo.mask = whilelo.value
  decide +kernel⟩

private def query : Query := ⟨0x25e01fe0#32,-1,row,row_mem,row_active⟩

private theorem query_ready : ∀ t ∈ patterns, t.active query.word query.floor → Ready t.descriptor start := by
  intro t ht ha
  have hk := active_unique masks_separated ht row_mem ha row_active
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ready | exfalso; revert hk; decide +kernel

public section

/-- The selected case and the architectural decoder return the very same
state for every Sail real carrier and PC. -/
theorem registered :
    ∃ q : Query, q.word = 0x25e01fe0#32 ∧ q.floor = -1 ∧
    (decoder Empty).select q = some whileloKey ∧
    ∃ e, lookup inventory whileloKey = some e ∧ WordResult e q.word start ∧
      Effects e.program ∧ census whileloKey e ∧ draws whileloKey e ∧ encProgs whileloKey e ∧
      ∃ x, e.program.encode x = 0x25e01fe0#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds start.regs ∧
      ∃ t, t.regs._P[0].setWidth 16 = 1#16 ∧
        t.regs.PSTATE = (Forms.AddSubImm.setNZCV 10#4 start.regs).PSTATE ∧ ∀ (real : Type) [SailReal real],
        (c.prog real x).run start = .ok () t ∧
        ∀ pc : Int, (__DecodeA64 (real := real) pc q.word : SailM Unit) start = .ok () t := by
  refine ⟨query,rfl,rfl,?_⟩
  have sel : (decoder Empty).select query = some whileloKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query query_ready
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨whilelo,whileloProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_whilelo (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,mem,ctx,step⟩ := result
  obtain ⟨t,bits,ps,hr⟩ := decoded
  refine ⟨x,enc,c,mem,ctx,t,bits,ps,?_⟩
  intro real _
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr real 0),hr real⟩

end
end IsaWitness.Chip.GB10.WhileloRegistry
