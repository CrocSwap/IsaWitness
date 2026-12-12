/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrExactQuery
public import IsaWitness.Chip.GB10.St1bAbortPost
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Base.Readiness

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

theorem gb10_st1bBr_walk_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (eq : encode x = q.word) (sel : (decoder Empty).select q = some st1bBrKey)
    (ready : Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (go : x.rm ≠ 31#5 → Forms.Sve.Mask.anyActive (pValue (pg x)
      (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) (width x) = true →
      (x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) →
      ∀ u : State, u.regs = Register.SEE.set st1bBr.seeIndex s.regs →
      u.mem = s.mem → CycleExecReady u → DataMemoryBacked u ∧ Mem.Store.MemPremises u ∧ ExecInvW [] u u) :
    (⟨st1bBrKey,st1bBr⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  refine gb10_st1bBr_exact_query q x s eq sel ready phase latch matched ?_
  intro valid active safe t u seed hr hm he ht pt ur um ue pu
  have regs := ur.trans hr
  obtain ⟨ram,mem,inv⟩ := go valid active safe u regs (um.trans hm) pu
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [regs]; exact ready.aarch64
  have enc : ThisInstrA64 u.regs := by
    rw [regs]
    exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have mt : MatchesChipFull gb10 u.regs := by rw [regs]; exact matched
  have hq := sveByteWriteQ_accSVEV2 u false true true seed
  rw [ur] at hq
  exact st1b_walk_post _ _ _ _ _ ha ram mem inv hq enc mt

end IsaWitness.Chip.GB10
end
