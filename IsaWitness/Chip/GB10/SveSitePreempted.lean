/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSitePendingWords
public import IsaWitness.Chip.GB10.SveSitePendingRam
public import IsaWitness.Chip.GB10.SveSitePendingView
public import IsaWitness.Chip.GB10.SveInterruptReturn
public import IsaWitness.Chip.GB10.SveStageOneELR
import all IsaWitness.Chip.GB10.SveSitePendingScope
import all IsaWitness.Chip.GB10.SveSitePending
import all IsaWitness.Chip.GB10.SveSiteImage
import all IsaWitness.Chip.GB10.SveSiteFetch
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open S3StoreOkSat.MappedRW (wCfg wAcc)
open IsaWitness.Std.Translate
namespace SveSiteExample

private theorem pending_hyp (w : BitVec 32) : SveFetchHyp (pending w) wCfg wAcc := by
  have H := hyp w
  refine ⟨(irq_view w).1,irq_access w,?_,H.noResidual,rfl,H.hnoReset,rfl,H.syncCfg,H.nonSecure,irq_ram w⟩
  refine .mapped (irq_scope w) (irq_mem w) ?_
  intro alt halt
  obtain ⟨ats,ng,gp,heq⟩ := fetch_ok w
  change alt ∈ (translate wCfg (memOf (image w)) (accessOf wAcc true) pc).alts at halt
  rw [heq,List.mem_singleton] at halt
  subst alt
  refine ⟨0x20000,ats,ng,gp,rfl,?_,by decide,?_⟩
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  · intro i hi
    exact (SveWordExample.backed (u := w) (0x20000 + i) (Or.inr (by omega))).1

end SveSiteExample

/-- Each roster offset admits an interrupt before a readable mapped
instruction. Its return address is the original PC at the final level. -/
theorem sve_site_preempted {pc : Nat} {w : BitVec 32} {k : Key model}
    (h : (pc,w,k) ∈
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
       (0xa1cac,0xe401e401#32,st1bBiKey)]) :
    ∃ (base : Nat) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      s.regs._PC.toNat = base + pc ∧ s.regs._PC.toNat % 4 = 0 ∧
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ cycleA64Word s = none ∧
      ∃ req final, cycleDraws s = .ok req s ∧
        TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) final ∧
        final.regs.PSTATE.EL ≠ EL0 ∧
        final.regs.bank_BitVec_64 (Exception.elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
        ∀ (real : Type) [SailReal real], (__TopLevel (real := real) () : SailM Unit) s = .ok () final := by
  have bounds : pc ≤ 0x0100000000000000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> decide
  have hw : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> decide +kernel
  have H := SveSiteExample.pending_hyp w
  obtain ⟨_,mt,view⟩ := SveSiteExample.irq_view w
  obtain ⟨req,t,draw,skip | taken⟩ := gb10_sve_poll H mt
  · exact (SveSiteExample.irq_poll_not_false w hw draw skip).elim
  have obs := sve_taken_no_word H draw taken
  have aligned : (SveSiteExample.pending w).regs._PC.toNat % 4 = 0 := by
    change (0x0100000000000000#64).toNat % 4 = 0
    decide
  let base := 0x0100000000000000 - pc
  have eq : (SveSiteExample.pending w).regs._PC.toNat = base + pc := (Nat.sub_add_cancel bounds).symm
  have top (real : Type) [SailReal real] :
      (__TopLevel (real := real) () : SailM Unit) (SveSiteExample.pending w) = .ok () t :=
    topLevel_eq_interruptEntry H.ready.cfg.debugOff draw taken
  obtain ⟨el,rec,off,cls,_,_,levels,level,receipt,_⟩ := gb10_sve_poll_receipt H mt taken
  obtain ⟨_,_,_,saved,_⟩ := receipt
  refine ⟨base,_,_,_,eq,aligned,H,mt,view,obs,req,t,draw,taken,?_,?_,top⟩
  · rw [level]
    rcases levels with rfl | rfl | rfl <;> decide
  · rw [level]
    exact saved

end IsaWitness.Chip.GB10
end
