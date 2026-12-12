/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.Ld1bPairRead
import all IsaWitness.Chip.GB10.Ld1bPairLane
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public import IsaWitness.Chip.GB10.Ld1bMappedRead
public import IsaWitness.Chip.GB10.Ld1bRegistryLoad
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open IsaWitness.Std.Leak IsaWitness.Std.Leak.Sve IsaWitness.Std.Cycle
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
public section

/-- The selected case and the architectural decoder return the very same
state for every Sail real carrier and PC. -/
theorem registered_pair :
    (decoder Empty).select query = some ld1bBiKey ∧
    ∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e query.word (start 5 1) ∧
      Effects e.program ∧ census ld1bBiKey e ∧ draws ld1bBiKey e ∧ encProgs ld1bBiKey e ∧
      ∃ x, e.program.encode x = 0xa400a000#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds (start 5 1).regs ∧
      ∃ t : State, t.regs._Z[0].extractLsb' 0 128 = 0x910000#128 ∧
        EventsPrefix (start 5 1) t ∧
        dataVATraceV3 (eventDelta (start 5 1) t) = [(some 1,1,false),(some 3,1,false)] ∧
        ∀ (real : Type) [SailReal real],
        (c.prog real x).run (start 5 1) = .ok () t ∧
        ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) (start 5 1) = .ok () t := by
  have sel : (decoder Empty).select query = some ld1bBiKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 5 1)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨ld1bBi,ld1bBiProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ld1bBi (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,mem,ctx,step⟩ := result
  obtain ⟨u,acc,data,init,ur,um,ue,q,go⟩ := decoded_to_load 5 1 (by decide +kernel)
  obtain ⟨r,w,a,b,pre,tr⟩ := pair_read 5 1 1960 none ur um q
  obtain ⟨t,h,ev,low⟩ := Pair.pair_lane a b data init
  have delta : eventDelta (start 5 1) t = eventDelta u w := by unfold eventDelta; rw [ev,ue]
  refine ⟨x,enc,c,mem,ctx,t,low,(EventsPrefix.of_eq ue).trans
    (pre.trans (EventsPrefix.of_eq ev)),by rw [delta,tr],?_⟩
  intro real _
  have hr (pc : Int) := (go real pc).trans h
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr 0),hr⟩

end
end IsaWitness.Chip.GB10.Ld1bRegistry
