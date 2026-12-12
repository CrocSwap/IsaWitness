/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneFrame
public import IsaWitness.Chip.GB10.SveReachedPc
public import IsaWitness.Chip.GB10.SveRetiredPc
public import IsaWitness.Chip.GB10.CntbStageOnePc
public import IsaWitness.Chip.GB10.WhileloStageOnePc
public import IsaWitness.Chip.GB10.Ld1bBiStageOnePc
public import IsaWitness.Chip.GB10.St1bBiStageOneIdle
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip.GB10.SveStageOneRetires
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option maxRecDepth 14000

/-- A stage 1 cycle returning to user mode executes sequentially. This
includes stores with active lanes and any fetch translation update. -/
theorem gb10_sve_stage_one_next {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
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
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    final.regs._PC = s.regs._PC + 4#64 := by
  obtain ⟨_,_,_,sX,reach,_,t,u,hDec,hPmu,hEnd,live,_⟩ :=
    gb10_sve_stage_one_frame H matched aligned view h ok user
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at h
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  obtain ⟨pc,branch⟩ := sve_reached_pc H reach
  have frame : t.regs._PC = sX.regs._PC ∧ t.regs.__BranchTaken = sX.regs.__BranchTaken ∧
      ThisInstrA64 t.regs := by
    rw [← eq] at hDec
    rcases stageKeys h with rfl | rfl | ⟨rfl | rfl,_⟩
    · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
      exact gb10_cntb_stage_one_pc q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
      exact gb10_whilelo_stage_one_pc q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
      exact gb10_ld1bBi_stage_one_pc q sX sel ready phase latch mt ram access inv t hDec
    · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
      rw [gb10_st1bBi_stage_one_frame q sX sel ready phase latch mt ram access inv t hDec]
      exact ⟨rfl,rfl,thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)⟩
  rw [sve_retired_pc live frame.2.2 (frame.2.1.trans branch) hPmu hEnd,frame.1,pc]

end IsaWitness.Chip.GB10
end
