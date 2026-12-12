/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bBrSparseGate
public import IsaWitness.Chip.GB10.St1bBrIndexedCut
import all IsaWitness.Chip.GB10.St1bOneRun
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import all IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBrProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak
namespace IsaWitness.Chip.GB10.St1bBrRegistry.Sparse
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

private theorem indexed_run {u t : State} {acc : AccessDescriptor}
    (ok : (Forms.Sve.Bytes.store 1#16 0xab#128 8 16
      (Forms.Sve.St1bBi.address 0 16 4094#64) acc).run u = .ok () t) :
    (Forms.Sve.Bytes.store 1#16 0xab#128 8 16
      (Forms.Sve.St1bBr.address (2047,2047)) acc).run u = .ok () t := by
    have complete := (Forms.Sve.Bytes.store_completed ..).mp ok
    apply (Forms.Sve.Bytes.store_completed ..).mpr
    have active : ((List.range' 0 16).filter fun (i : Nat) => Forms.Sve.Mask.active 1#16 (8 : Nat) i) = [0] :=
      by decide
    rw [active] at complete ⊢
    cases complete with
    | cons step tail =>
      cases tail
      exact .cons step (.nil _)

private theorem indexed_decoder :
    ∃ t : State, (start 1#16 2047#64).mem.get? 0x20ffe = some 0#8 ∧ t.mem = (start 1#16 2047#64).mem.insert 0x20ffe 0xab#8 ∧
      t.mem.get? 0x20ffe = some 0xab#8 ∧ EventsPrefix (start 1#16 2047#64) t ∧
      dataVATraceV3 (eventDelta (start 1#16 2047#64) t) = [(some 4094, 1, true)] ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start 1#16 2047#64) =
          .ok () t := by
  obtain ⟨u, acc, hr, hm, he, hq, go⟩ := indexed_to_store
  have cfg (va : BitVec 64) : Translate.cfgAt u va = Translate.cfgAt S3StoreOkSat.s1 va :=
    (Ld1bRegistry.cfg_setup 1#16 2047#64 2095 (some 0xab#2048) hr va).trans (CntbRegistry.same_cfg va)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  have ram := Ld1bRegistry.ram_setup 1#16 2047#64 2095 (some 0xab#2048) hr hm
  have mem := Ld1bRegistry.mem_setup 1#16 2047#64 2095 (some 0xab#2048) hr
  have inv := Ld1bRegistry.inv_setup 1#16 2047#64 2095 (some 0xab#2048) hr []
  obtain ⟨t, ok, old, put, _, _, pre, tr⟩ := St1bRegistry.One.one_run cfg hm ha ram mem inv hq
  have retained : t.mem.get? 0x20ffe = some 0xab#8 := by rw [put]; simp
  rw [hm] at old put
  refine ⟨t, old, put, retained, (EventsPrefix.of_eq he).trans pre, ?_, fun real _ pc => (go real pc).trans (indexed_run ok)⟩
  unfold eventDelta at tr ⊢
  rw [he] at tr
  exact tr

/-- X0 supplies both the base and nonzero index. The selected case and decoder
write the low byte of Z0 to VA 4094, with a single data event. -/
public theorem registered_indexed :
    ∃ (q : Query) (s : State), q.word = 0xe4004000#32 ∧ q.floor = -1 ∧
    s.regs.gpr[0] = 2047#64 ∧ s.regs._P[0] = 1#256 ∧ s.regs._Z[0] = 0xab#2048 ∧
    (decoder Empty).select q = some st1bBrKey ∧
    ∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e q.word s ∧
      Effects e.program ∧ census st1bBrKey e ∧ draws st1bBrKey e ∧ encProgs st1bBrKey e ∧
      ∃ x, e.program.encode x = 0xe4004000#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, s.mem.get? 0x20ffe = some 0#8 ∧ t.mem = s.mem.insert 0x20ffe 0xab#8 ∧
        t.mem.get? 0x20ffe = some 0xab#8 ∧ EventsPrefix s t ∧
        dataVATraceV3 (eventDelta s t) = [(some 4094, 1, true)] ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .ok () t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc q.word : SailM Unit) s =
            .ok () t := by
  have sel : (decoder Empty).select query = some st1bBrKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 1 2047)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨st1bBr,st1bBrProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_st1bBr (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨query,(start 1#16 2047#64),rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,hcase,ctx,step⟩ := result
  obtain ⟨t,old,put,retained,pre,tr,hr⟩ := indexed_decoder
  refine ⟨x,enc,c,hcase,ctx,t,old,put,retained,pre,tr,?_⟩
  intro real _
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr real 0),hr real⟩

end IsaWitness.Chip.GB10.St1bBrRegistry.Sparse
