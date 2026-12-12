/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveBaseProfile
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import IsaWitness.Std.Base.Draw
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

public import IsaWitness.Chip.GB10.Ld1bWalkLevel
import IsaWitness.Chip.GB10.SveActiveBase
import IsaWitness.Chip.GB10.SveEmptyBase
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
import all IsaWitness.Chip.GB10.Ld1bBiSeedCut
import all IsaWitness.Std.Base.Run.Defs
public import IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
public import IsaWitness.Chip.GB10.Ld1bAbortPost
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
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
open Sail.ConcurrencyInterfaceV1 IsaWitness.Std.LdstKit

private theorem base_ok (rn : BitVec 5) (active : Bool) (idle fetch : Prog) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) {t : State}
    (ran : (selectBase rn active idle fetch).run s = .ok () t) :
    ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (if active then fetch else idle).run u = .ok () t := by
  by_cases safe : rn.toNat ≠ 31 ∨ spBad s.regs = false
  · cases active
    · obtain ⟨u,hr,hm,he,h⟩ := sve_empty_base rn idle fetch s safe
      exact ⟨u,hr,hm,he,h.symm.trans ran⟩
    · obtain ⟨u,hr,hm,he,h⟩ := sve_active_base rn idle fetch s safe
      exact ⟨u,hr,hm,he,h.symm.trans ran⟩
  have sp : rn.toNat = 31 := Classical.byContradiction fun ne => safe (.inl ne)
  have bad : spBad s.regs = true := by
    cases h : spBad s.regs
    · exact False.elim (safe (.inr h))
    · rfl
  cases active
  · let u := bumpState 514 s
    obtain ⟨check,took⟩ := undef_pure .bool trivial (nextLabel 514 s) u
    simp only [selectBase,Bool.not_false,ite_true,sp,beq_self_eq_true] at ran
    rw [Prog.run_choose,took] at ran
    cases check
    · exact ⟨u,rfl,rfl,rfl,ran⟩
    · obtain ⟨z,h⟩ := sp_taken idle u (Decode.cycleExecReady_sameRegs (by rfl : u.regs = s.regs) phase) matched bad
      change (spCheckProg idle).run u = _ at ran
      rw [h] at ran
      cases ran
  · obtain ⟨z,h⟩ := sp_taken fetch s phase matched bad
    simp only [selectBase,Bool.not_true,Bool.false_eq_true,ite_false,sp,beq_self_eq_true,ite_true,h] at ran
    cases ran

theorem finish_frame (x : Fields) (s : State)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (t : State) (tr : t.regs = Register.SEE.set ld1bBi.seeIndex s.regs) (tm : t.mem = s.mem)
    (phase : CycleExecReady t) (z : State)
    (ran : (finish x (lengthAt s.regs).toNat).run t = .ok () z) :
    z.regs.gpr = s.regs.gpr ∧ z.regs._P = s.regs._P := by
  let vl := (lengthAt s.regs).toNat
  let n := predicateSize vl
  let m := pValue (pg x) n t.regs
  obtain ⟨u,b,i,d,seed,ur,um,_,eq⟩ := seed_base x vl t m rfl
  let acc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed t.regs
  let k := transfer x m i d acc
  have mt : MatchesChipFull gb10 t.regs := by rw [tr]; exact matched
  obtain ⟨v,vr,vm,_,bad⟩ := base_ok x.rn (Mask.anyActive m 8) (k b)
    (.peek (Bytes.base x.rn) k) u
    (Decode.cycleExecReady_sameRegs ur phase) (ur.symm ▸ mt) (eq.symm.trans ran)
  have rv := vr.trans ur
  have pv := Decode.cycleExecReady_sameRegs (t := v) rv phase
  obtain ⟨back,prem,hI⟩ := sve_walk_frame ram mem inv (rv.trans tr) (vm.trans (um.trans tm)) pv
  have hq : SveByteReadQ v 1 acc := by
    unfold acc
    rw [← rv]
    exact sveByteReadQ_accSVEV2 v false true _ seed
  have enc : ThisInstrA64 v.regs := by
    rw [rv,tr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  have frame (a : BitVec 64) (ok : (k a).run v = .ok () z) :
      z.regs.gpr = s.regs.gpr ∧ z.regs._P = s.regs._P := by
    rcases ld1b_walk_profile m (zt x) d i n (address x.imm4.toInt n a)
      witFp hI.1.1.1.1.user.aarch64 back prem hI hq enc (rv.symm ▸ mt) with
      ⟨_,_,done,regs,_⟩ | ⟨_,fault,_⟩
    · cases ok.symm.trans done
      rw [regs,rv,tr]
      exact ⟨rfl,rfl⟩
    · cases ok.symm.trans fault
  split at bad
  · rw [Prog.run_peek] at bad
    exact frame _ bad
  · exact frame _ bad

end Ld1bRegistry
end IsaWitness.Chip.GB10
end
