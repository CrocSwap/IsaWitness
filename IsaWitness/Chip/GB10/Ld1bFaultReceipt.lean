/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryFault
public import IsaWitness.Std.Cycle.Proof.Sve.TransferReceipt
public import IsaWitness.Std.Cycle.RegistryV2.Sve.FaultWord
import IsaWitness.Std.Cycle.Proof.S3WriteFpSee
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Model.UserView.LocAlg
import Sail.AbstractRealRat

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

/-- Before dispatch, setting SEE to its old value leaves the access setup unchanged. -/
public theorem before_dispatch (m : BitVec 16) (b : BitVec 64) (z : Option (BitVec 2048)) {s : State}
    (hr : s.regs = (match z with
      | none => setup m b CntbRegistry.start.regs
      | some v => SimdReg.updateZ 0 v (setup m b CntbRegistry.start.regs)))
    (hm : s.mem = CntbRegistry.start.mem) :
    ExecInv s s ∧ DataMemoryBacked s ∧ Mem.Store.MemPremises s := by
  have same : s.regs = regsAt m b (Register.SEE.get s.regs) z CntbRegistry.start.regs := by
    cases z <;> simp only [regsAt, hr, Register.SEE, Regs.ref_Int, UserView.LocAlg.regmap_set_self]
  exact ⟨(inv_setup m b _ z same []).1, ram_setup m b _ z same hm, mem_setup m b _ z same⟩

/-- Every active immediate load on this mapping that returns ExceptionTaken
ends above EL0. The failed read supplies that fact independently of the
decoder's exception theorem. -/
public theorem active_higher (real : Type) [SailReal real] (m b) (active : Forms.Sve.Mask.anyActive m 8 = true)
    {t : State} (hRun : (__DecodeA64 (real := real) 0 query.word : SailM Unit) (start m b) =
      .error (.User (.Error_ExceptionTaken ())) t) : t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨u,acc,d,src,hr,hm,_,hq,go⟩ := decoded_to_load m b active
  have ha : u.regs.PSTATE.nRW = 0#1 := (inv m b hr []).1.1.1.1.user.aarch64
  exact Cycle.Proof.Sve.higher_el (Cycle.Proof.Sve.load_receipt m 0 16
    (Forms.Sve.Ld1bBi.address 0 16 b) d src writeFpOK_SEE ha (ram m b hr hm)
    (mem m b hr) (inv m b hr _) hq ((go real 0).symm.trans hRun))

/-- Address 4094 completes, 4096 faults. The same terminal state has both
the singleton trace and the signed exception receipt. -/
public theorem sparse_taken :
    let s := start 0x25#16 4094#64
    (decoder Empty).select query = some ld1bBiKey ∧
    ∃ e, lookup inventory ld1bBiKey = some e ∧ ∃ t, EventsPrefix s t ∧
      dataVATraceV3 (eventDelta s t) = [(some 4094, 1, false)] ∧ t.regs.PSTATE.EL ≠ 0#2 ∧
      ExcTakenDone (takenWrites e.program.writes ++ callWrites e.program.calls ++ [.bInt .SEE]) s t ∧
      ∀ (real : Type) [SailReal real] (pc : Int), (__DecodeA64 (real := real) pc query.word : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨sel,_,_,_,_,_,_,_,_,_,_,_,_,t,pre,tr,ran⟩ := registered_sparse_fault
  have bad := (ran Rat).2 0
  have hi := active_higher Rat 0x25#16 4094#64 (by decide) bad
  obtain ⟨inv0,hb,hm⟩ := before_dispatch 0x25#16 4094#64 none (s := start 0x25#16 4094#64) rfl rfl
  obtain ⟨k,hk,e,hit,done⟩ := registered_taken query (query_ready _ _) inv0 hb hm Rat 0 bad hi
  have eq := Option.some.inj (hk.symm.trans sel)
  subst k
  exact ⟨sel,e,hit,t,pre,tr,hi,done,fun real _ => (ran real).2⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
