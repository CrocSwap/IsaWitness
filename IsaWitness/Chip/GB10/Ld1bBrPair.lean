/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bPairZero
public import IsaWitness.Chip.GB10.Ld1bPairWalk
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBrProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Chip.GB10.Ld1bBrReady
open IsaWitness.Std.Forms.Sve.Ld1bBr
open IsaWitness.Std.Leak IsaWitness.Std.Leak.Sve IsaWitness.Std.Cycle
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
public section

/-- The selected case and the architectural decoder return the very same
state for every Sail real carrier and PC. -/
theorem registered_pair :
    let b := 0x8000000000000000#64
    (decoder Empty).select query = some ld1bBrKey ∧
    ∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e query.word (start 5 b) ∧
      Effects e.program ∧ census ld1bBrKey e ∧ draws ld1bBrKey e ∧ encProgs ld1bBrKey e ∧
      ∃ x, e.program.encode x = 0xa4004000#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds (start 5 b).regs ∧
      ∃ t : State,
      EventsPrefix (start 5 b) t ∧ dataVATraceV3 (eventDelta (start 5 b) t) = [(some 0,1,false),(some 2,1,false)] ∧
      offset fields.rm (start 5 b).regs = b ∧ b ≠ 0 ∧
      t.regs._Z[0].extractLsb' 0 128 = 0#128 ∧ ∀ (real : Type) [SailReal real],
        (c.prog real x).run (start 5 b) = .ok () t ∧
        ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) (start 5 b) = .ok () t := by
  let b := 0x8000000000000000#64
  have sel : (decoder Empty).select query = some ld1bBrKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 5 b)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨ld1bBr,ld1bBrProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ld1bBr (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,mem,ctx,step⟩ := result
  obtain ⟨u,acc,data,init,ur,um,ue,q,go⟩ := active_to_load 5 b (by decide +kernel)
  obtain ⟨mid,r,first,second,pre,tr⟩ := Ld1bRegistry.pair_read_zero 5 b 1899 (some 123) ur um q
  rw [← show address (b,b) 0 = 0#64 by unfold b; decide +kernel] at first
  rw [← show address (b,b) 2 = 2#64 by unfold b; decide +kernel] at second
  obtain ⟨t,h,ev,low⟩ := two_lanes (address (b,b)) first second data init
  have delta : eventDelta (start 5 b) t = eventDelta u r := by unfold eventDelta; rw [ev,ue]
  refine ⟨x,enc,c,mem,ctx,t,(EventsPrefix.of_eq ue).trans
    (pre.trans (EventsPrefix.of_eq ev)),by rw [delta,tr],?_,by decide +kernel,low,?_⟩
  · change ((CntbRegistry.start.regs.gpr.set 0 b)[0]?).getD 0 = b
    simp
  intro real _
  have hr (pc : Int) := (go real pc).trans h
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr 0),hr⟩

end
end IsaWitness.Chip.GB10.Ld1bBrRegistry
