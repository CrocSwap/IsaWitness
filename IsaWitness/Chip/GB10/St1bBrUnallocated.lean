/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrUnallocatedExit
import all IsaWitness.Std.Model.BtiStep
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
public import IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10.St1bBrUnallocated
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 380000

@[expose] public section

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Chip.GB10.CntbRegistry (start)

/-- The selected mask includes Rm=31. Both BTI cases raise Undefined
after the length draws, before any data access. -/
theorem registered :
    (decoder Empty).select query = some st1bBrKey ∧
    ∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e query.word start ∧
      exitState.events = start.events ∧ exitState.mem = start.mem ∧
      ∃ x, e.program.encode x = 0xe41f4000#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds start.regs ∧
      ∀ (real : Type) [SailReal real], (c.prog real x).run start =
        .error (.User (.Error_Undefined ())) exitState ∧
        ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) start =
          .error (.User (.Error_Undefined ())) exitState := by
  have sel : (decoder Empty).select query = some st1bBrKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,_⟩ := run_registered query query_ready
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have eq : e = ⟨st1bBr,st1bBrProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_st1bBr (base := fun _ => none) (R := Empty) bundle))
  subst e
  refine ⟨sel,_,hit,result,exit_frame.2.2,exit_frame.2.1,?_⟩
  obtain ⟨x,enc,uniq,c,mem,ctx,step⟩ := result
  have ex := uniq fields encoding
  subst x
  refine ⟨fields,encoding,c,mem,ctx,?_⟩
  intro real _
  have err : (c.prog real fields).run start = .error (.User (.Error_Undefined ())) exitState := by
    change c ∈ EodCases.cases St1bBr.body st1bBr.seeIndex [] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact rejected false
    · obtain rfl := List.mem_singleton.mp tail
      exact rejected true
  exact ⟨err,fun pc => (step real (fun h => by cases h) pc).trans err⟩

end
end IsaWitness.Chip.GB10.St1bBrUnallocated
