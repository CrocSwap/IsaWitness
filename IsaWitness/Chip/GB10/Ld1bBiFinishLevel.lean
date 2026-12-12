/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem base_level (rn : BitVec 5) (active : Bool) (idle fetch : Prog) (s : State)
    {ex : exception} {t : State}
    (ran : (selectBase rn active idle fetch).run s = .error (.User ex) t)
    (base : rn.toNat ≠ 31) :
    ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (if active then fetch else idle).run u = .error (.User ex) t := by
  cases active
  · obtain ⟨u,hr,hm,he,h⟩ := sve_empty_base rn idle fetch s (.inl base)
    exact ⟨u,hr,hm,he,h.symm.trans ran⟩
  · obtain ⟨u,hr,hm,he,h⟩ := sve_active_base rn idle fetch s (.inl base)
    exact ⟨u,hr,hm,he,h.symm.trans ran⟩

/-- Stage 1 loads use a general register base. Their byte faults all exit EL0. -/
theorem finish_level (x : Fields) (s : State)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (t : State) (tr : t.regs = Register.SEE.set ld1bBi.seeIndex s.regs) (tm : t.mem = s.mem)
    (phase : CycleExecReady t) (ex : exception) (z : State)
    (ran : (finish x (lengthAt s.regs).toNat).run t = .error (.User ex) z) (base : x.rn.toNat ≠ 31) :
    z.regs.PSTATE.EL ≠ EL0 := by
  intro hUser
  let vl := (lengthAt s.regs).toNat
  let n := predicateSize vl
  let m := pValue (pg x) n t.regs
  obtain ⟨u,b,i,d,seed,ur,um,_,eq⟩ := seed_base x vl t m rfl
  let acc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed t.regs
  let k := transfer x m i d acc
  have mt : MatchesChipFull gb10 t.regs := by rw [tr]; exact matched
  obtain ⟨v,vr,vm,_,bad⟩ := base_level x.rn (Mask.anyActive m 8) (k b)
    (.peek (Bytes.base x.rn) k) u
    (eq.symm.trans ran) base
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
  have impossible (a : BitVec 64) (err : (k a).run v = .error (.User ex) z) : False := by
    rcases ld1b_walk_level m (zt x) d i n (address x.imm4.toInt n a)
      witFp hI.1.1.1.1.user.aarch64 back prem hI hq enc (rv.symm ▸ mt) with
      ⟨_,_,ok,_⟩ | ⟨_,fault,hEl⟩
    · cases err.symm.trans ok
    · cases err.symm.trans fault
      exact hEl hUser
  split at bad
  · rw [Prog.run_peek] at bad
    exact impossible _ bad
  · exact impossible _ bad

end Ld1bRegistry
end IsaWitness.Chip.GB10
end
