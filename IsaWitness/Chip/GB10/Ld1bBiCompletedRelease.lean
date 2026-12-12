/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiExactQuery
public import IsaWitness.Chip.GB10.Ld1bBiSeedCut
public import IsaWitness.Chip.GB10.Ld1bCompletedPost
import all IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public import IsaWitness.Chip.GB10.Ld1bBiInactiveRelease
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
public import IsaWitness.Chip.GB10.Ld1bBiGuardRelease
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.Ld1bBiIdleRelease
public import IsaWitness.Chip.GB10.SveSelectedWord
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve

namespace Ld1bRegistry
/-- A caller supplies facts only for the SVE descriptor constructed by this load. -/
@[expose] def ActiveWalk (x : Fields) (s : State) (P : State → AccessDescriptor → Prog → Prop) : Prop :=
  let vl := (lengthAt s.regs).toNat
  let n := predicateSize vl
  let m := pValue (pg x) n s.regs
  Mask.anyActive m 8 = true → (x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) →
  ∀ (u : State) (init : BitVec vl) (data : BitVec 8) (seed : AccessDescriptor),
    u.regs = Register.SEE.set ld1bBi.seeIndex s.regs → u.mem = s.mem → u.events = s.events →
    CycleExecReady u →
    let acc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed u.regs
    P u acc (load m (zt x) n (address x.imm4.toInt n (Bytes.base x.rn s.regs)) acc data init)

theorem active_walk_post {x : Fields} {s : State}
    (post : ActiveWalk x s (fun u acc p => SveByteReadQ u 1 acc →
      DecoderOutcome p.run u ∧ CntdTerminal p.run u))
    (active : Mask.anyActive (pValue (pg x) (predicateSize (lengthAt s.regs).toNat) s.regs) 8 = true)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) : ExactTransferPost x s := by
  unfold ExactTransferPost
  intro vl n m t tr tm te _ tp u _ _ _ ur _ _ _ p eq
  have mask : pValue (pg x) (predicateSize vl) t.regs = m := by rw [tr]; rfl
  have good : x.rn.toNat ≠ 31 ∨ LdstKit.spBad t.regs = false := by rw [tr]; exact safe
  obtain ⟨v,i,d,seed,vr,vm,ve,go⟩ := seed_cut x vl t m mask active good
  have baseEq : Bytes.base x.rn t.regs = Bytes.base x.rn s.regs := by rw [tr]; rfl
  rw [baseEq,← vr] at go
  have res := post active safe v i d seed (vr.trans tr) (vm.trans tm) (ve.trans te)
    (Decode.cycleExecReady_sameRegs vr tp) (sveByteReadQ_accSVEV2 v false true _ seed)
  have same := eq.symm.trans go
  exact ⟨decoderOutcome_of_eq same res.1,CntdTerminal.transfer ((vr.trans tr).trans ur.symm) same res.2⟩
end Ld1bRegistry

theorem gb10_ld1bBi_completed_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey) (eq : encode x = q.word)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (walks : Ld1bRegistry.ActiveWalk x s (fun u _ p =>
      u.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked u ∧ Mem.Store.MemPremises u ∧
      ExecInvW [] u u ∧ ∃ v, p.run u = .ok () v)) :
    (⟨ld1bBiKey,ld1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  refine gb10_ld1bBi_exact_query_release q x s sel eq ready phase latch matched
    (Ld1bRegistry.active_walk_post ?_)
  unfold Ld1bRegistry.ActiveWalk
  intro vl n m active safe u i d seed hr hm he hp acc hq
  obtain ⟨ha,ram,mem,inv,t,ran⟩ := walks active safe u i d seed hr hm he hp
  exact ld1b_completed_post m (zt x) d i n
    (address x.imm4.toInt n (Bytes.base x.rn s.regs)) witFp ha ram mem inv hq ran

end IsaWitness.Chip.GB10
end
