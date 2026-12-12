/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bRegistryGate
import all IsaWitness.Chip.GB10.St1bFirstGate
import all IsaWitness.Chip.GB10.St1bFirstStore
import all IsaWitness.Chip.GB10.SveFirstStoreFault
import all IsaWitness.Std.UserView.Frame.Internal.SeeScope
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Kit.Translate.Internal.View
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak
namespace IsaWitness.Chip.GB10.St1bRegistry.First
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

private theorem fault_decoder :
    ∃ t : State, t.mem = start.mem ∧ EventsPrefix start t ∧
      dataVATraceV3 (eventDelta start t) = [] ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) start =
          .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨u, acc, hr, hm, he, hq, go⟩ := decoded_to_store
  have cfg (va : BitVec 64) : Translate.cfgAt u va = Translate.cfgAt S3StoreOkSat.s1 va :=
    (Ld1bRegistry.cfg_setup 1#16 4096#64 2148 (some 0xab#2048) hr va).trans (CntbRegistry.same_cfg va)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  have ram := Ld1bRegistry.ram_setup 1#16 4096#64 2148 (some 0xab#2048) hr hm
  have mem := Ld1bRegistry.mem_setup 1#16 4096#64 2148 (some 0xab#2048) hr
  have inv := Ld1bRegistry.inv_setup 1#16 4096#64 2148 (some 0xab#2048) hr []
  obtain ⟨t, bad, kept, pre, silent⟩ := first_store_preserved cfg hm ha ram mem inv hq
    (Forms.Sve.St1bBi.address 0 16 4096#64) (by decide)
  refine ⟨t,kept.trans hm,(EventsPrefix.of_eq he).trans pre,?_,fun real _ pc => (go real pc).trans bad⟩
  unfold eventDelta at silent ⊢
  rw [he] at silent
  exact silent

/-- With lane zero active and VA 4096 unmapped, both paths take the exception
without committing a byte or emitting any data event. -/
public theorem registered :
    ∃ (q : Query) (s : State), q.word = 0xe400e000#32 ∧ q.floor = -1 ∧
    s.regs.gpr[0] = 4096#64 ∧ s.regs._P[0] = 1#256 ∧ s.regs._Z[0] = 0xab#2048 ∧
    (decoder Empty).select q = some st1bBiKey ∧
    ∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s ∧
      Effects e.program ∧ census st1bBiKey e ∧ draws st1bBiKey e ∧ encProgs st1bBiKey e ∧
      ∃ x, e.program.encode x = 0xe400e000#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, t.mem = s.mem ∧ EventsPrefix s t ∧
        dataVATraceV3 (eventDelta s t) = [] ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc q.word : SailM Unit) s =
            .error (.User (.Error_ExceptionTaken ())) t := by
  have sel : (decoder Empty).select query = some st1bBiKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query query_ready
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨st1bBi,st1bBiProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_st1bBi (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨query,start,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,hcase,ctx,step⟩ := result
  obtain ⟨t,kept,pre,tr,hr⟩ := fault_decoder
  refine ⟨x,enc,c,hcase,ctx,t,kept,pre,tr,?_⟩
  intro real _
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr real 0),hr real⟩

end IsaWitness.Chip.GB10.St1bRegistry.First
