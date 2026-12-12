/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.DupRegistryFinish
import all IsaWitness.Chip.GB10.DupRegistryReady
import all IsaWitness.Chip.GB10.DupRegistryGate
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.DupProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.DupRegistry
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
public section

/-- The selected case and the architectural decoder return the very same
state for every Sail real carrier and PC. -/
theorem registered :
    (decoder Empty).select query = some dupKey ∧
    ∃ e, lookup inventory dupKey = some e ∧ WordResult e query.word start ∧
      Effects e.program ∧ census dupKey e ∧ draws dupKey e ∧ encProgs dupKey e ∧
      ∃ x, e.program.encode x = 0x05e03800#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds start.regs ∧
      ∃ t, t.regs = SimdReg.updateZ 0 (expected.zeroExtend 2048) dispatched.regs ∧
        t.regs._Z[0] = 0x0123456789abcdef0123456789abcdef#2048 ∧
        t.regs._Z[0] ≠ start.regs._Z[0] ∧ t.regs.PSTATE = start.regs.PSTATE ∧
        t.mem = start.mem ∧ t.events = start.events ∧ ∀ (real : Type) [SailReal real],
        (c.prog real x).run start = .ok () t ∧
        ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) start = .ok () t := by
  have sel : (decoder Empty).select query = some dupKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query query_ready
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨dup,dupProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_dup (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,mem,ctx,step⟩ := result
  obtain ⟨t,regs,hm,hev,hr⟩ := decoded
  refine ⟨x,enc,c,mem,ctx,t,regs,?_,?_,?_,hm,hev,?_⟩
  · rw [regs]; rfl
  · rw [regs]
    change 0x0123456789abcdef0123456789abcdef#2048 ≠ 0#2048
    decide +kernel
  · rw [regs]; rfl
  intro real _
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr real 0),hr real⟩

end
end IsaWitness.Chip.GB10.DupRegistry
