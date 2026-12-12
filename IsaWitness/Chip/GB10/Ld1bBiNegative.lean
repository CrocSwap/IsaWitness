/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bImmediateLoad
public import IsaWitness.Chip.GB10.Ld1bMappedOffset
public import IsaWitness.Chip.GB10.Ld1bBrLane
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.Ld1bRegistryGate
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Leak IsaWitness.Std.Leak.Sve IsaWitness.Std.Cycle
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

/-- LD1B Z0.B, P0/Z, [X0, #-1, MUL VL]. X0 holds 16, so the byte
comes from VA zero. Its value reaches Z0, and the other lanes clear. -/
public theorem registered_negative :
    ∃ q : Query, q.word = 0xa40fa000#32 ∧ q.floor = -1 ∧
    (decoder Empty).select q = some ld1bBiKey ∧
    ∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e q.word (start 1 16) ∧
      ∃ x, e.program.encode x = 0xa40fa000#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds (start 1 16).regs ∧
      ∃ (v : BitVec 8) (t : State), (start 1 16).mem.get? 0x20000 = some v ∧
      EventsPrefix (start 1 16) t ∧ dataVATraceV3 (eventDelta (start 1 16) t) = [(some 0,1,false)] ∧
      t.regs._Z[0].extractLsb' 0 128 = v.zeroExtend 128 ∧ ∀ (real : Type) [SailReal real],
        (c.prog real x).run (start 1 16) = .ok () t ∧
        ∀ pc : Int, (__DecodeA64 (real := real) pc q.word : SailM Unit) (start 1 16) = .ok () t := by
  have active : row.active 0xa40fa000#32 (-1) := ⟨of_decide_eq_true rfl,by
    change 0xa40fa000#32 &&& ld1bBi.mask = ld1bBi.value
    decide +kernel⟩
  let q : Query := ⟨0xa40fa000#32,-1,row,row_mem,active⟩
  obtain ⟨_,e,hit,_,result,_⟩ := run_pattern (base := fun _ => none) (R := Empty)
    (p := bundle) inventory_facts row_mem active (ready 1 16)
  refine ⟨q,rfl,rfl,pattern_first masks_separated row_mem active,e,hit,result,?_⟩
  have heq : e = ⟨ld1bBi,ld1bBiProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ld1bBi (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  obtain ⟨x,enc,_,c,mem,ctx,step⟩ := result
  obtain ⟨u,acc,data,init,ur,um,ue,hq,go⟩ := immediate_load 15 1 16 (by decide +kernel)
  obtain ⟨v,r,ok,byte,pre,tr⟩ := mapped_offset 1 16 1960 none ur um hq
  obtain ⟨t,h,ev,low⟩ := Ld1bBrRegistry.one_lane
    (Forms.Sve.Ld1bBi.address (15#4).toInt 16 16) (by decide +kernel) ok data init
  rw [um] at byte
  have delta : eventDelta (start 1 16) t = eventDelta u r := by unfold eventDelta; rw [ev,ue]
  refine ⟨x,enc,c,mem,ctx,v,t,byte,(EventsPrefix.of_eq ue).trans
    (pre.trans (EventsPrefix.of_eq ev)),by rw [delta,tr],low,?_⟩
  intro real _
  have eq : Forms.Sve.Ld1bBi.encode ⟨15,0,0,0⟩ = 0xa40fa000#32 := by decide +kernel
  have hr (pc : Int) := (go real pc).trans h
  simp only [eq] at hr
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr 0),hr⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
