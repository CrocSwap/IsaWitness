/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrExactQuery
public import IsaWitness.Chip.GB10.Ld1bCompletedPost
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.Ld1bBrInactiveRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof Leak.Sve
set_option maxRecDepth 16000

theorem gb10_ld1bBr_completed_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (eq : encode x = q.word) (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (go : let vl := (lengthAt s.regs).toNat
          let p := Sail.Int.toNatChecked (Int.ediv vl 8)
          x.rm ≠ 31#5 → Forms.Sve.Mask.anyActive (pValue (pg x) p s.regs) 8 = true →
          (x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) →
          ∀ u : State, u.regs = Register.SEE.set ld1bBr.seeIndex s.regs →
            u.mem = s.mem → u.events = s.events → CycleExecReady u →
          ∀ (seed : AccessDescriptor) (data : BitVec 8) (init : BitVec vl),
            let act := (load (pValue (pg x) p s.regs) (zt x) p
              (address (base x.rn s.regs, offset x.rm s.regs))
              (Mem.accSVEV2 .MemOp_LOAD false true true seed s.regs) data init).run
            (∃ W : Footprint, ∃ sX : State, WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧
              DataMemoryBacked sX ∧ Mem.Store.MemPremises sX ∧ ExecInvW W sX u) ∧
            ∃ t, act u = .ok () t) :
    (⟨ld1bBrKey,ld1bBr⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  refine gb10_ld1bBr_exact_query q x s eq sel ready phase latch matched ?_
  intro vl p rm active safe u hr hm he live seed data init
  obtain ⟨⟨W,sX,hw,ha,ram,mem,inv⟩,t,ran⟩ := go rm active safe u hr hm he live seed data init
  have hq := sveByteReadQ_accSVEV2 u false true true seed
  rw [hr] at hq
  exact ld1b_completed_post (pValue (pg x) p s.regs) (zt x) data init p
    (address (base x.rn s.regs, offset x.rm s.regs)) hw ha ram mem inv hq ran

end IsaWitness.Chip.GB10
