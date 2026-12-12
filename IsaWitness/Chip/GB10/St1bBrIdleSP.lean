/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bBrSPReady
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Base.Run.Defs
public import IsaWitness.Chip.GB10.St1bBrSPIdle
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBrProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.St1bBrSP
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak

/-- All lanes inactive. Memory, the raw event log and the dispatched registers are unchanged. -/
public theorem registered_idle_sp (b : BitVec 64) :
    let s := start 0#16 b
    s.regs.SP_EL0 ≠ Align_bits s.regs.SP_EL0 16 ∧
    (decoder Empty).select query = some st1bBrKey ∧
    ∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e query.word s ∧
      Effects e.program ∧ census st1bBrKey e ∧ draws st1bBrKey e ∧ encProgs st1bBrKey e ∧
      ∃ x, e.program.encode x = 0xe40043e0#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, t.events = s.events ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        t.mem = s.mem ∧ t.regs = (dispatched 0 b).regs ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .ok () t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) s =
            .ok () t := by
  have sel : (decoder Empty).select query = some st1bBrKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 0#16 b)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨st1bBr,st1bBrProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_st1bBr (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨(misaligned 0 b).2,sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,hcase,ctx,step⟩ := result
  obtain ⟨u,acc,init,ur,um,ue,a,go⟩ := decoded_to_store 0 b (by decide +kernel)
  have ok : (store 0#16 init 8 16 (address a) acc).run u = .ok () u := by rfl
  refine ⟨x,enc,c,hcase,ctx,u,ue,?_,um,ur,?_⟩
  · simp [eventDelta, ue, dataVATraceV3_nil]
  intro real _
  have hr (pc : Int) := (go real pc).trans ok
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr 0),hr⟩

end IsaWitness.Chip.GB10.St1bBrSP
