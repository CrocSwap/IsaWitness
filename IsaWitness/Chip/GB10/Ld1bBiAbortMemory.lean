/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bPrefixMemory
public import IsaWitness.Chip.GB10.Ld1bPrefixFault
public import IsaWitness.Chip.GB10.Ld1bBiAbortTrace
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
public import IsaWitness.Chip.GB10.Ld1bBiFinishAbortTrace
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public import IsaWitness.Chip.GB10.Ld1bWalkLevel
import IsaWitness.Chip.GB10.SveActiveBase
import IsaWitness.Chip.GB10.SveEmptyBase
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
import all IsaWitness.Chip.GB10.Ld1bBiSeedCut
import all IsaWitness.Std.Base.Run.Defs
public import IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
public import IsaWitness.Chip.GB10.Ld1bAbortPost
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.Ld1bBiExactQuery
public import IsaWitness.Chip.GB10.Ld1bBiSeedCut
public import IsaWitness.Chip.GB10.Ld1bCompletedPost
import all IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public import IsaWitness.Chip.GB10.Ld1bBiInactiveRelease
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
public import IsaWitness.Chip.GB10.Ld1bBiGuardRelease
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.Ld1bBiIdleRelease
public import IsaWitness.Chip.GB10.SveSelectedWord
public import IsaWitness.Chip.GB10.SveMemoryFinishError
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.Ld1bBiFinishLevel
public import IsaWitness.Chip.GB10.Ld1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
public import IsaWitness.Chip.GB10.Ld1bBiEntryRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
public import IsaWitness.Chip.GB10.SveBaseMemory
public import IsaWitness.Chip.GB10.SveMemoryErrorMem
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

/-- The first failing active lane and the exact translation update on
the memory produced by all preceding reads, including the empty prefix. -/
@[expose] def AbortMemory (x : Fields) (s z : State) : Prop :=
  let n := predicateSize (lengthAt s.regs).toNat
  let m := pValue (pg x) n s.regs
  let addr := address x.imm4.toInt n (Bytes.base x.rn s.regs)
  ∃ v acc, v.regs = Register.SEE.set ld1bBi.seeIndex s.regs ∧ v.mem = s.mem ∧
    SveByteReadQ v 1 acc ∧ Mask.anyActive m 8 = true ∧ Ld1bPrefixMemory m n addr acc v z

theorem finish_abort_memory (x : Fields) (s : State)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (t : State) (tr : t.regs = Register.SEE.set ld1bBi.seeIndex s.regs) (tm : t.mem = s.mem)
    (phase : CycleExecReady t) (z : State)
    (ran : (finish x (lengthAt s.regs).toNat).run t = .error (.User (.Error_ExceptionTaken ())) z) :
    z.mem = s.mem ∨ AbortMemory x s z := by
  apply Classical.byContradiction
  intro deny
  let vl := (lengthAt s.regs).toNat
  let n := predicateSize vl
  let m := pValue (pg x) n t.regs
  obtain ⟨u,b,i,d,seed,ur,um,_,eq⟩ := seed_base x vl t m rfl
  let acc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed t.regs
  let k := transfer x m i d acc
  have mt : MatchesChipFull gb10 t.regs := by rw [tr]; exact matched
  rcases sve_base_memory x.rn (Mask.anyActive m 8) (k b)
    (.peek (Bytes.base x.rn) k) u
    (Decode.cycleExecReady_sameRegs ur phase) (ur.symm ▸ mt) (eq.symm.trans ran) with
    saved | ⟨v,vr,vm,_,bad⟩
  · exact deny (.inl (saved.trans (um.trans tm)))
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
  have trace (a : BitVec 64) (err : (k a).run v = .error (.User (.Error_ExceptionTaken ())) z) :
      Ld1bPrefixMemory m n (address x.imm4.toInt n a) acc v z :=
    ld1b_prefix_memory m (zt x) d i n (address x.imm4.toInt n a)
      hI.1.1.1.1.user.aarch64 back prem hI hq enc (rv.symm ▸ mt) err
  split at bad
  · rw [Prog.run_peek,rv,tr] at bad
    have fault := trace _ bad
    have mask : m = pValue (pg x) n s.regs := by unfold m; rw [tr]; rfl
    rw [mask] at fault
    exact deny (.inr ⟨v,acc,rv.trans tr,vm.trans (um.trans tm),hq,ld1b_fault_active fault,fault⟩)
  · rename_i off
    exact off (ld1b_fault_active (trace _ bad))

end Ld1bRegistry
theorem gb10_ld1bBi_abort_memory {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z) :
    z.mem = s.mem ∨ ex = .Error_ExceptionTaken () ∧
      ∃ x, encode x = q.word ∧ Ld1bRegistry.AbortMemory x s z := by
  have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word hit.2
  rw [← eq] at ran
  rcases sve_memory_error_mem ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (binding x) (decode_eq x) ram mem inv
    (Ld1bRegistry.finish_taken x s latch matched ram mem inv) z ran with
    same | ⟨taken,u,hr,hm,ph,bad⟩
  · exact .inl same
  have kind : ex = .Error_ExceptionTaken () := by cases ex <;> first | contradiction | rfl
  subst ex
  rcases Ld1bRegistry.finish_abort_memory x s latch matched ram mem inv u hr hm ph z bad with
    same | trace
  · exact .inl same
  · exact .inr ⟨rfl,x,eq,trace⟩

end IsaWitness.Chip.GB10
end
