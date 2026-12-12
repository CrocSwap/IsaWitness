/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRegistryDecode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.CntbProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.CntbRegistry
set_option autoImplicit false
set_option maxRecDepth 16000
public section

/-- The selected case and the architectural decoder return the very same
state for every Sail real carrier and PC. -/
theorem registered :
    (decoder Empty).select query = some cntbKey ∧
    ∃ e, lookup inventory cntbKey = some e ∧ WordResult e query.word start ∧
      Effects e.program ∧ census cntbKey e ∧ draws cntbKey e ∧ encProgs cntbKey e ∧
      ∃ x, e.program.encode x = 0x0420e3e0#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds start.regs ∧
      ∃ t, t.regs.gpr[0] = 16#64 ∧ ∀ (real : Type) [SailReal real],
        (c.prog real x).run start = .ok () t ∧
        ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) start = .ok () t := by
  have sel : (decoder Empty).select query = some cntbKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query query_ready
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨cntb,cntbProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_cntb (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,mem,ctx,step⟩ := result
  obtain ⟨t,x0,hr⟩ := decoded
  refine ⟨x,enc,c,mem,ctx,t,x0,?_⟩
  intro real _
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr real 0),hr real⟩

end
end IsaWitness.Chip.GB10.CntbRegistry
