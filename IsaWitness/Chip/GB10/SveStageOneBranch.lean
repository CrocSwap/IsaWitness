/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTakenReady
import IsaWitness.Chip.GB10.CntbTakenBranch
import IsaWitness.Chip.GB10.WhileloTakenBranch
import IsaWitness.Chip.GB10.Ld1bBiTakenBranch
import IsaWitness.Chip.GB10.St1bBiTakenBranch
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Chip.GB10.SveStageOneRetires
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

theorem gb10_sve_stage_one_branch {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s sF sX z : State} {drawn : __InstrEnc × BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (h : (s.regs._PC.toNat - base,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)])
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.__BranchTaken = true := by
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at h
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  rw [← eq] at bad
  rcases stageKeys h with rfl | rfl | ⟨rfl | rfl,baseOk⟩
  · exact gb10_cntb_taken_branch q sX sel (sve_fetch_ready cntb (by decide +kernel) rfl H reach)
      phase latch mt z bad
  · exact gb10_whilelo_taken_branch q sX sel (sve_fetch_ready whilelo (by decide +kernel) rfl H reach)
      phase latch mt z bad
  · exact gb10_ld1bBi_taken_branch q sX sel (sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach)
      phase latch mt ram access inv z bad (by rw [eq]; exact baseOk)
  · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    have hit := (sve_selected_word q st1bBi (by simp [patterns]) sel ready).1
    obtain ⟨x,word⟩ := Forms.Sve.St1bBi.encode_onto q.word hit.2
    rw [← word] at bad
    have rn := Forms.Sve.St1bBi.field_rn x
    rw [word,eq] at rn
    exact gb10_st1bBi_taken_branch x sX ready phase latch mt ram access inv
      (.inl (by rw [← rn]; exact baseOk)) z bad
end IsaWitness.Chip.GB10
end
