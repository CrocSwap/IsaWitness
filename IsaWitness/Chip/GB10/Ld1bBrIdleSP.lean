/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.Ld1bBrSPReady
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.Ld1bEmptyLoad
public import IsaWitness.Chip.GB10.Ld1bBrSPCut
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBrProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bBrSP
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak

/-- The default CHECKSPNONEACTIVE choice skips the check on SP=1. Z0 is cleared at VL=128 and even the raw event log is unchanged. -/
public theorem registered_empty_sp (b : BitVec 64) :
    let s := start 0#16 b
    s.regs.SP_EL0 = 1#64 ∧ s.regs.SP_EL0 ≠ Align_bits s.regs.SP_EL0 16 ∧
    (decoder Empty).select query = some ld1bBrKey ∧
    ∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e query.word s ∧
      Effects e.program ∧ census ld1bBrKey e ∧ draws ld1bBrKey e ∧ encProgs ld1bBrKey e ∧
      ∃ x, e.program.encode x = 0xa40043e0#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, t.events = s.events ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        s.regs._Z[0].extractLsb' 0 128 = 123#128 ∧
        t.regs._Z[0].extractLsb' 0 128 = 0#128 ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .ok () t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) s =
            .ok () t := by
  have sel : (decoder Empty).select query = some ld1bBrKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 0#16 b)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨ld1bBr,ld1bBrProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ld1bBr (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨rfl,(by change 1#64 ≠ Align_bits 1#64 16; decide +kernel),sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,hcase,ctx,step⟩ := result
  obtain ⟨u,acc,data,init,_,_,ue,a,go⟩ := decoded_to_load 0 b (by decide +kernel)
  obtain ⟨t,ok,et,zero⟩ := Ld1bRegistry.empty_load u (address a) acc data init
  have ev := et.trans ue
  refine ⟨x,enc,c,hcase,ctx,t,ev,?_,?_,zero,?_⟩
  · simp [eventDelta, ev, dataVATraceV3_nil]
  · simp [start,SimdReg.updateZ] <;> rfl
  intro real _
  have hr (pc : Int) := (go real pc).trans ok
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr 0),hr⟩

end IsaWitness.Chip.GB10.Ld1bBrSP
