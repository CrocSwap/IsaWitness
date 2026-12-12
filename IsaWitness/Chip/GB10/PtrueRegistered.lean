/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.PtrueRegistryGate
public import IsaWitness.Chip.GB10.PtrueResult
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.PtrueRegistry
open IsaWitness.Chip.GB10.CntbRegistry (start)
open IsaWitness.Std.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
public section

/-- The selected case and the architectural decoder return the very same
state for every Sail real carrier and PC. -/
theorem registered :
    (decoder Empty).select query = some ptrueKey ∧
    ∃ e, lookup inventory ptrueKey = some e ∧ WordResult e query.word start ∧
      Effects e.program ∧ census ptrueKey e ∧ draws ptrueKey e ∧ encProgs ptrueKey e ∧
      ∃ x, e.program.encode x = 0x25d8e3e0#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds start.regs ∧
      ∃ t, t.regs._P[0] = 0x101#256 ∧ t.regs._P[0] ≠ start.regs._P[0] ∧
        t.regs.PSTATE = start.regs.PSTATE ∧ t.regs = Write.updateP 0 0x101#256 dispatched.regs ∧
         ∀ (real : Type) [SailReal real],
        (c.prog real x).run start = .ok () t ∧
        ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) start = .ok () t := by
  have sel : (decoder Empty).select query = some ptrueKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query query_ready
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨ptrue,ptrueProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ptrue (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,mem,ctx,step⟩ := result
  obtain ⟨u,ur,go⟩ := to_finish
  obtain ⟨t,z,ok,regs⟩ := finish_ok u
  rw [ur] at regs
  have val : Write.predicateValue dispatched.regs._P[0] 0x101#16 z = 0x101#256 := by
    cases z <;> decide +kernel
  rw [val] at regs
  have pt : t.regs._P[0] = 0x101#256 := by rw [regs]; simp [Write.updateP]
  refine ⟨x,enc,c,mem,ctx,t,pt,?_,?_,regs,?_⟩
  · rw [pt]; decide +kernel
  · rw [regs]; rfl
  intro real _
  have hr (pc : Int) := (go real pc).trans ok
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr 0),hr⟩

end
end IsaWitness.Chip.GB10.PtrueRegistry
