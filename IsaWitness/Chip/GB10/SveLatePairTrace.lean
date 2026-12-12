/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bLateTakenTrace
public import IsaWitness.Chip.GB10.Ld1bLateExit
import all IsaWitness.Chip.GB10.SveLateWriteDirection
import all IsaWitness.Chip.GB10.SveLateReadDirection
import all IsaWitness.Chip.GB10.SveLateWritePc
public import IsaWitness.Chip.GB10.SveLateHost
import all IsaWitness.Chip.GB10.SveLatePairFrame
import all IsaWitness.Chip.GB10.SveLateReceipt
public import IsaWitness.Chip.GB10.SveLateEvents
public import IsaWitness.Chip.GB10.SveTraceEndEsr
public import IsaWitness.Chip.GB10.SvePatternBranch
import all IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Chip.GB10.St1bLateTakenTrace
public import IsaWitness.Chip.GB10.St1bLateExit
import all IsaWitness.Chip.GB10.SveLateReady
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveLateImage
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000
open IsaWitness.Std.Exception
open IsaWitness.Std.Leak (EventsPrefix dataVATraceV3 eventDelta)

/-- The two images differ only in two instruction bytes. Each records
one completed byte, takes the EL2 vector at 0x400, and reports the fault
at the next page with the corresponding read/write syndrome bit. -/
theorem gb10_sve_late_pair_trace {real : Type} [SailReal real] :
    ∃ (initial final : Bool → State) (c : Translate.Cfg) (acc : AccessDescriptor),
      (initial false).regs = (initial true).regs ∧
      (∀ x, (initial false).mem.get? x ≠ (initial true).mem.get? x ↔
        x = 0x20001 ∨ x = 0x20003) ∧
      (initial true).mem.get? 0x20ffe = some 0#8 ∧
      (final true).mem = (initial true).mem.insert 0x20ffe 0xab#8 ∧
      (final false).mem = (initial false).mem ∧
      ∀ write : Bool, let s := initial write
                      let t := final write
                      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ s.regs._PC = 0#64 ∧
                      cycleA64Word s = some (if write then 0xe400e000#32 else 0xa400a000#32) ∧
                      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
                      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some 4094,1,write)] ∧
                      t.regs.gpr = s.regs.gpr ∧ t.regs.PSTATE.EL = EL2 ∧ t.regs._PC = 0x400#64 ∧
                      t.regs.bank_BitVec_64 (elrOf EL2) = 0#64 ∧
                      t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf EL2) = 4096#64 ∧
                      ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
                      (Release.Boundary.entryEsr t).getLsbD 6 = write := by
  obtain ⟨r,rf,rx,dr,hr,_,mr,vr,rr,pr,sr,ir,ar⟩ :=
    SveLateExample.ready_pair 0xa400a000#32 (.inr rfl)
  obtain ⟨w,wf,wx,dw,hw,_,mw,vw,rw',pw,sw,iw,aw⟩ :=
    SveLateExample.ready_pair 0xe400e000#32 (.inl rfl)
  obtain ⟨zr,ra,kept,rpre,rtr,rty,_,_,rtrace,_,fault⟩ :=
    ld1b_late_taken_trace hr rr mr ir (sr.trans ar)
  have rdec := fault real
  obtain ⟨zw,wdec,_,_,orig,put,_,⟨wa,wty,_,_,wtrace⟩,wpre,wtr⟩ :=
    st1b_late_taken_trace (real := real) hw rw' iw mw pw vw sw aw
  obtain ⟨ro,re,rt,rOk,rd,rl,_⟩ := gb10_ld1bBi_late_exit hr rr mr rdec
  obtain ⟨wo,we,wt,wOk,wd,wl,_⟩ := gb10_st1bBi_late_exit hw rw' mw wdec
  refine ⟨(fun b => if b then w else r),(fun b => if b then wt else rt),
    S3StoreOkSat.MappedRW.wCfg,S3StoreOkSat.MappedRW.wAcc,
    ir.trans iw.symm,?_,orig,wl.trans put,rl.trans (kept.trans sr),?_⟩
  · intro x
    change r.mem.get? x ≠ w.mem.get? x ↔ _
    rw [ar,aw]
    exact SveWordExample.late_pair_frame x
  intro write
  cases write
  · let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
    have hp : p ∈ patterns := by simp [patterns,p]
    have branch := gb10_sve_pattern_branch hr mr rr p hp (by decide +kernel) rdec
    obtain ⟨pre,eq,gpr,saved,far,ec,_⟩ :=
      sve_late_receipt hr mr rr pr vr p hp (by decide +kernel) rdec rtrace rty rpre re rd
    have el := (sve_late_target hr rr ir mr rty rtrace).2 _ re branch rd
    have pc := (sve_late_write_pc hr rr ir rtrace re branch rd).1
    rw [el] at saved far
    refine ⟨hr,mr,pr,ro,rOk,pre,eq.trans rtr,gpr,el,pc,saved,far,ec,?_⟩
    change (Release.Boundary.entryEsr rt).getLsbD 6 = false
    rw [sve_end_esr re branch rd]
    exact (sve_late_read_direction hr rr mr ir (sr.trans ar) rdec).2
  · let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
    have hp : p ∈ patterns := by simp [patterns,p]
    have branch := gb10_sve_pattern_branch hw mw rw' p hp (by decide +kernel) wdec
    obtain ⟨pre,eq,gpr,saved,far,ec,_⟩ :=
      sve_late_receipt hw mw rw' pw vw p hp (by decide +kernel) wdec wtrace wty wpre we wd
    have el := (sve_late_target hw rw' iw mw wty wtrace).2 _ we branch wd
    have pc := (sve_late_write_pc hw rw' iw wtrace we branch wd).1
    rw [el] at saved far
    refine ⟨hw,mw,pw,wo,wOk,pre,eq.trans wtr,gpr,el,pc,saved,far,ec,?_⟩
    change (Release.Boundary.entryEsr wt).getLsbD 6 = true
    rw [sve_end_esr we branch wd]
    exact (sve_late_write_direction hw rw' iw mw pw vw sw aw wdec).2
end IsaWitness.Chip.GB10
end
