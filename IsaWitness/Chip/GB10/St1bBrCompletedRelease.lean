/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrExactQuery
public import IsaWitness.Chip.GB10.St1bCompletedPost
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

theorem gb10_st1bBr_completed_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (eq : encode x = q.word) (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (go : x.rm ≠ 31#5 → Forms.Sve.Mask.anyActive (pValue (pg x)
      (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) (width x) = true →
      (x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) →
      ∀ (t u : State) (seed : AccessDescriptor),
      t.regs = Register.SEE.set st1bBr.seeIndex s.regs →
      t.mem = s.mem → t.events = s.events → t.tags = s.tags → CycleExecReady t →
      u.regs = t.regs → u.mem = t.mem → u.events = t.events → CycleExecReady u →
      let vl := (SimdLength.lengthAt s.regs).toNat
      let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) t.regs
      let walk := Bytes.store mask (zValue (zt x) vl t.regs) (width x) (lanes x vl)
        (address (Bytes.base x.rn t.regs, offset x.rm t.regs))
        (Mem.accSVEV2 .MemOp_STORE false true true seed t.regs)
      u.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked u ∧ Mem.Store.MemPremises u ∧
      ExecInvW [] u u ∧ ∃ v, walk.run u = .ok () v) :
    (⟨st1bBrKey,st1bBr⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  refine gb10_st1bBr_exact_query q x s eq sel ready phase latch matched ?_
  intro valid active safe t u seed hr hm he ht pt ur um ue pu
  obtain ⟨ha,ram,mem,inv,v,ok⟩ := go valid active safe t u seed hr hm he ht pt ur um ue pu
  have hq := sveByteWriteQ_accSVEV2 u false true true seed
  rw [ur] at hq
  exact st1b_completed_post ha ram mem inv hq ok

end IsaWitness.Chip.GB10
end
