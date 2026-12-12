/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bRegistryGate
import all IsaWitness.Chip.GB10.St1bOneGate
import all IsaWitness.Chip.GB10.St1bOneStore
import all IsaWitness.Chip.GB10.St1bOneRun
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
namespace IsaWitness.Chip.GB10.St1bRegistry.One
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

private theorem success_decoder :
    ∃ t : State, start.mem.get? 0x20ffe = some 0#8 ∧ t.mem = start.mem.insert 0x20ffe 0xab#8 ∧
      Translate.el0ReadByte? t 4094#64 = some 0xab#8 ∧
      (∀ y : BitVec 64, y.getLsbD 55 = false → y.toNat % 2 ^ 56 ≠ 4094 →
        Translate.el0ReadByte? t y = Translate.el0ReadByte? start y) ∧ EventsPrefix start t ∧
      dataVATraceV3 (eventDelta start t) = [(some 4094, 1, true)] ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) start =
          .ok () t := by
  obtain ⟨u, acc, hr, hm, he, hq, go⟩ := decoded_to_store
  have cfg (va : BitVec 64) : Translate.cfgAt u va = Translate.cfgAt S3StoreOkSat.s1 va :=
    (Ld1bRegistry.cfg_setup 1#16 4094#64 2148 (some 0xab#2048) hr va).trans (CntbRegistry.same_cfg va)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  have ram := Ld1bRegistry.ram_setup 1#16 4094#64 2148 (some 0xab#2048) hr hm
  have mem := Ld1bRegistry.mem_setup 1#16 4094#64 2148 (some 0xab#2048) hr
  have inv := Ld1bRegistry.inv_setup 1#16 4094#64 2148 (some 0xab#2048) hr []
  obtain ⟨t, ok, old, put, readback, frame, pre, tr⟩ := one_run cfg hm ha ram mem inv hq
  rw [hm] at old put
  refine ⟨t, old, put, readback, ?_, (EventsPrefix.of_eq he).trans pre, ?_,
    fun real _ pc => (go real pc).trans ok⟩
  · intro y low ne
    rw [frame y low ne]
    have same : Translate.cfgAt u y = Translate.cfgAt start y :=
      (Translate.Proof.cfgAt_regs_only dispatched u y hr).trans (UserView.SeeScope.cfgAt_See start 2148 y)
    unfold Translate.el0ReadByte? Translate.memOf
    rw [same,hm]
  · unfold eventDelta at tr ⊢
    rw [he] at tr
    exact tr

/-- The selected ST1B case and decoder write one byte with an exact trace and lower-half frame. -/
public theorem registered :
    ∃ (q : Query) (s : State), q.word = 0xe400e000#32 ∧ q.floor = -1 ∧
    s.regs.gpr[0] = 4094#64 ∧ s.regs._P[0] = 1#256 ∧ s.regs._Z[0] = 0xab#2048 ∧
    (decoder Empty).select q = some st1bBiKey ∧
    ∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s ∧
      Effects e.program ∧ census st1bBiKey e ∧ draws st1bBiKey e ∧ encProgs st1bBiKey e ∧
      ∃ x, e.program.encode x = 0xe400e000#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, s.mem.get? 0x20ffe = some 0#8 ∧ t.mem = s.mem.insert 0x20ffe 0xab#8 ∧
        Translate.el0ReadByte? t 4094#64 = some 0xab#8 ∧
        (∀ y : BitVec 64, y.getLsbD 55 = false → y.toNat % 2 ^ 56 ≠ 4094 →
          Translate.el0ReadByte? t y = Translate.el0ReadByte? s y) ∧ EventsPrefix s t ∧
        dataVATraceV3 (eventDelta s t) = [(some 4094, 1, true)] ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .ok () t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc q.word : SailM Unit) s =
            .ok () t := by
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
  obtain ⟨t,old,put,readback,frame,pre,tr,hr⟩ := success_decoder
  refine ⟨x,enc,c,hcase,ctx,t,old,put,readback,frame,pre,tr,?_⟩
  intro real _
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr real 0),hr real⟩

end IsaWitness.Chip.GB10.St1bRegistry.One
