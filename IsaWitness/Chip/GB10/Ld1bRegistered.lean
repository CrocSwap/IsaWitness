/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bMappedRead
public import IsaWitness.Chip.GB10.Ld1bOneLane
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
theorem registered :
    (decoder Empty).select query = some ld1bBiKey ∧
    ∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e query.word (start 1 0) ∧
      Effects e.program ∧ census ld1bBiKey e ∧ draws ld1bBiKey e ∧ encProgs ld1bBiKey e ∧
      ∃ x, e.program.encode x = 0xa400a000#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds (start 1 0).regs ∧
      ∃ (v : BitVec 8) (t : State), (start 1 0).mem.get? 0x20000 = some v ∧
      EventsPrefix (start 1 0) t ∧ dataVATraceV3 (eventDelta (start 1 0) t) = [(some 0,1,false)] ∧
      (∃ init : BitVec 128, ∃ r : State, (Forms.Sve.Write.writeZ 0
        ((List.range' 1 15).foldl (fun a i => Forms.Sve.Fill.put i 0#8 a)
          (Forms.Sve.Fill.put 0 v init))).run r = .ok () t) ∧ ∀ (real : Type) [SailReal real],
        (c.prog real x).run (start 1 0) = .ok () t ∧
        ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) (start 1 0) = .ok () t := by
  have sel : (decoder Empty).select query = some ld1bBiKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 1 0)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨ld1bBi,ld1bBiProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ld1bBi (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,mem,ctx,step⟩ := result
  obtain ⟨u,acc,data,init,ur,um,ue,q,go⟩ := decoded_to_load 1 0 (by decide +kernel)
  obtain ⟨v,r,ok,byte,pre,tr⟩ := mapped_read ur um q
  obtain ⟨t,h,ev,wr,_⟩ := one_lane ok data init
  rw [um] at byte
  have delta : eventDelta (start 1 0) t = eventDelta u r := by unfold eventDelta; rw [ev,ue]
  refine ⟨x,enc,c,mem,ctx,v,t,byte,(EventsPrefix.of_eq ue).trans
    (pre.trans (EventsPrefix.of_eq ev)),by rw [delta,tr],⟨init,r,wr⟩,?_⟩
  intro real _
  have hr (pc : Int) := (go real pc).trans h
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr 0),hr⟩

end
end IsaWitness.Chip.GB10.Ld1bRegistry
