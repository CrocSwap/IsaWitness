/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiExactQuery
public import IsaWitness.Chip.GB10.St1bCompletedPost
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

open IsaWitness.Std.RegistryV2 IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes

open Cycle Cycle.Proof

theorem gb10_st1bBi_completed_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (sel : (decoder Empty).select q = some st1bBiKey) (eq : encode x = q.word) (ready : Ready st1bBi s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (callback : (x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) →
      Mask.anyActive (pValue (pg x)
        (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs) (width x) = true →
      ∀ (u : State) (seed : AccessDescriptor),
      u.regs = Register.SEE.set st1bBi.seeIndex s.regs → u.mem = s.mem →
      u.events = s.events → CycleExecReady u →
      let vl := (SimdLength.lengthAt s.regs).toNat
      let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let walk := Bytes.store mask (zValue (zt x) vl s.regs) (width x) (lanes x vl)
        (address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs))
        (Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed s.regs)
      u.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked u ∧ Mem.Store.MemPremises u ∧
      ExecInvW [] u u ∧ ∃ v, walk.run u = .ok () v) :
    (⟨st1bBiKey,st1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by

  refine gb10_st1bBi_exact_query q x s sel eq ready phase latch matched ?_
  intro safe active u seed hr hm he pu
  obtain ⟨ha,ram,mem,inv,v,ok⟩ := callback safe active u seed hr hm he pu
  have hq := sveByteWriteQ_accSVEV2 u false true (x.rn.toNat != 31) seed
  rw [hr] at hq
  exact st1b_completed_post ha ram mem inv hq ok

end IsaWitness.Chip.GB10
end
