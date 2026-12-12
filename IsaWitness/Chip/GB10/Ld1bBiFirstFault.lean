/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryLoad
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveFirstLoadFault
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

private theorem first_decoder :
    ∃ t, t.mem = (start 1#16 4096#64).mem ∧ EventsPrefix (start 1#16 4096#64) t ∧
      dataVATraceV3 (eventDelta (start 1#16 4096#64) t) = [] ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start 1#16 4096#64) =
          .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨u, acc, d, src, hr, hm, he, hq, go⟩ := decoded_to_load 1#16 4096#64 (by decide)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  obtain ⟨t, bad, kept, pre, tr⟩ := first_load_preserved (same_cfg _ _ hr) hm ha (ram _ _ hr hm) (mem _ _ hr)
    (inv _ _ hr []) hq (Forms.Sve.Ld1bBi.address 0 16 4096#64) (by decide) 0 d src
  refine ⟨t, kept.trans hm, (EventsPrefix.of_eq he).trans pre, ?_, fun real _ pc => (go real pc).trans bad⟩
  unfold eventDelta at tr ⊢
  rw [he] at tr
  exact tr

/-- The selected LD1B case and full decoder fault at the first active byte. -/
public theorem registered_first_fault :
    let s := start 1#16 4096#64
    (decoder Empty).select query = some ld1bBiKey ∧
    ∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e query.word s ∧
      Effects e.program ∧ census ld1bBiKey e ∧ draws ld1bBiKey e ∧ encProgs ld1bBiKey e ∧
      ∃ x, e.program.encode x = 0xa400a000#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t, t.mem = s.mem ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) s =
            .error (.User (.Error_ExceptionTaken ())) t := by
  have sel : (decoder Empty).select query = some ld1bBiKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 1#16 4096#64)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨ld1bBi,ld1bBiProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ld1bBi (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,hcase,ctx,step⟩ := result
  obtain ⟨t,kept,pre,tr,hr⟩ := first_decoder
  refine ⟨x,enc,c,hcase,ctx,t,kept,pre,tr,?_⟩
  intro real _
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr real 0),hr real⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
