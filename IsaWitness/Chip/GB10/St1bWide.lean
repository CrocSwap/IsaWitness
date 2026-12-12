/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bWideGate
public import IsaWitness.Chip.GB10.St1bWideBytes
import all IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.St1bWideRun
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBrProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak
namespace IsaWitness.Chip.GB10.St1bBrRegistry.Wide
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

private theorem wide_decoder :
    ∃ t : State, t.mem = ((start 0x101#16 2046#64).mem.insert 0x20ffc 0xab#8).insert 0x20ffd 0xcd#8 ∧
        t.mem.get? 0x20ffc = some 0xab#8 ∧ Translate.el0ReadByte? t 4092#64 = some 0xab#8 ∧ Translate.el0ReadByte? t 4093#64 = some 0xcd#8 ∧
        t.mem.get? 0x20ffd = some 0xcd#8 ∧ EventsPrefix (start 0x101#16 2046#64) t ∧
      dataVATraceV3 (eventDelta (start 0x101#16 2046#64) t) = [(some 4092, 1, true), (some 4093, 1, true)] ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start 0x101#16 2046#64) =
          .ok () t := by
  obtain ⟨u, acc, hr, hm, he, hq, go⟩ := decoded_to_store
  have cfg (va : BitVec 64) : Translate.cfgAt u va = Translate.cfgAt S3StoreOkSat.s1 va :=
    (Ld1bRegistry.cfg_setup 0x101#16 2046#64 2095 (some 0x11223344556677cd88776655443322ab#2048) hr va).trans (CntbRegistry.same_cfg va)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  have ram := Ld1bRegistry.ram_setup 0x101#16 2046#64 2095 (some 0x11223344556677cd88776655443322ab#2048) hr hm
  have mem := Ld1bRegistry.mem_setup 0x101#16 2046#64 2095 (some 0x11223344556677cd88776655443322ab#2048) hr
  have inv := Ld1bRegistry.inv_setup 0x101#16 2046#64 2095 (some 0x11223344556677cd88776655443322ab#2048) hr []
  obtain ⟨t, ok, put, first, rd0,rd1, second, pre, tr⟩ := St1bRegistry.Pair.wide_run cfg hm ha ram mem inv hq
    (Forms.Sve.St1bBr.address (2046,2046)) (by decide) (by decide)
  rw [hm] at put
  refine ⟨t, put, first, rd0,rd1, second, (EventsPrefix.of_eq he).trans pre, ?_, fun real _ pc => (go real pc).trans ok⟩
  unfold eventDelta at tr ⊢
  rw [he] at tr
  exact tr

/-- The selected indexed store writes distinct bytes at VA 4092 and 4093,
taking only the low byte from each 64-bit lane. -/
public theorem registered_wide :
    ∃ (q : Query) (s : State), q.word = 0xe4604000#32 ∧ q.floor = -1 ∧
    s.regs.gpr[0] = 2046#64 ∧ s.regs._P[0] = 0x101#256 ∧ s.regs._Z[0] = 0x11223344556677cd88776655443322ab#2048 ∧
    (decoder Empty).select q = some st1bBrKey ∧
    ∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e q.word s ∧
      Effects e.program ∧ census st1bBrKey e ∧ draws st1bBrKey e ∧ encProgs st1bBrKey e ∧
      ∃ x, e.program.encode x = 0xe4604000#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, t.mem = (s.mem.insert 0x20ffc 0xab#8).insert 0x20ffd 0xcd#8 ∧
        t.mem.get? 0x20ffc = some 0xab#8 ∧ Translate.el0ReadByte? t 4092#64 = some 0xab#8 ∧ Translate.el0ReadByte? t 4093#64 = some 0xcd#8 ∧
        t.mem.get? 0x20ffd = some 0xcd#8 ∧ EventsPrefix s t ∧
        dataVATraceV3 (eventDelta s t) = [(some 4092, 1, true), (some 4093, 1, true)] ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .ok () t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc q.word : SailM Unit) s =
            .ok () t := by
  have sel : (decoder Empty).select query = some st1bBrKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 0x101 2046)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨st1bBr,st1bBrProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_st1bBr (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨query,(start 0x101#16 2046#64),rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,hcase,ctx,step⟩ := result
  obtain ⟨t,put,first,rd0,rd1,second,pre,tr,hr⟩ := wide_decoder
  refine ⟨x,enc,c,hcase,ctx,t,put,first,rd0,rd1,second,pre,tr,?_⟩
  intro real _
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr real 0),hr real⟩

end IsaWitness.Chip.GB10.St1bBrRegistry.Wide
