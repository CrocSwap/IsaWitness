/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMemoryFinishOk
public import IsaWitness.Chip.GB10.Ld1bBiFinishTaken
import all IsaWitness.Chip.GB10.Ld1bBiFinishFrame
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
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

private theorem finish_flags (x : Fields) (s : State)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (t : State) (tr : t.regs = Register.SEE.set ld1bBi.seeIndex s.regs) (tm : t.mem = s.mem)
    (phase : CycleExecReady t) (z : State)
    (ran : (finish x (lengthAt s.regs).toNat).run t = .ok () z) :
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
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
      z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
    rcases ld1b_walk_profile m (zt x) d i n (address x.imm4.toInt n a)
      witFp hI.1.1.1.1.user.aarch64 back prem hI hq enc (rv.symm ▸ mt) with
      ⟨_,_,done,regs,_⟩ | ⟨_,fault,_⟩
    · cases ok.symm.trans done
      rw [regs,rv,tr]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · cases ok.symm.trans fault
  split at bad
  · rw [Prog.run_peek] at bad
    exact frame _ bad
  · exact frame _ bad

end Ld1bRegistry

theorem gb10_ld1bBi_decode_flags {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word hit.2
  rw [← eq] at ran
  obtain ⟨_,u,hr,hm,ph,ok⟩ := sve_memory_finish_ok ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ => Ld1bRegistry.finish_taken x s latch matched ram mem inv) z ran
  exact Ld1bRegistry.finish_flags x s latch matched ram mem inv u hr hm ph z ok

end IsaWitness.Chip.GB10
end
