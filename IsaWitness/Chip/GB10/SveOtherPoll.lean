/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveOtherSites
public import IsaWitness.Chip.GB10.SveSitePreempted
import all IsaWitness.Chip.GB10.SveSitePreempted
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.SveSitePending
import all IsaWitness.Chip.GB10.SveSiteImage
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

/-- The four additional representatives each admit both a quiet decoder
entry and an interrupt at the same mapped PC with the same fetch view. -/
theorem sve_other_poll (w : BitVec 32)
    (hw : w ∈ [0x05e03800,0x25d8e3e0,0xa4004000,0xe4004000]) :
    ∃ (quiet s : State) (cq c : Translate.Cfg) (aq acc : AccessDescriptor),
      quiet.regs._PC = s.regs._PC ∧ s.regs._PC = 0x0100000000000000#64 ∧
      SveFetchHyp quiet cq aq ∧ MatchesChipFull gb10 quiet.regs ∧
      fetchWord? quiet quiet.regs._PC = some w ∧ cycleA64Word quiet = some w ∧
      (∃ sF sX drawn, ReachExec quiet sF sX drawn w) ∧
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ cycleA64Word s = none ∧
      ∃ req final, cycleDraws s = .ok req s ∧
        TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) final ∧
        final.regs.PSTATE.EL ≠ EL0 ∧
        final.regs.bank_BitVec_64 (Exception.elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
        ∀ (real : Type) [SailReal real], (__TopLevel (real := real) () : SailM Unit) s = .ok () final := by
  obtain ⟨quiet,cq,aq,pc,_,Q,mq,vq,fq,reach⟩ := sve_other_sites w hw
  have check : CycleEventsSat.pendCheck (SveSiteExample.pending w) = false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> decide +kernel
  have H := SveSiteExample.pending_hyp w
  obtain ⟨_,mt,view⟩ := SveSiteExample.irq_view w
  obtain ⟨req,t,draw,skip | taken⟩ := gb10_sve_poll H mt
  · unfold CycleEventsSat.pendCheck at check
    simp only [draw,skip,Bool.true_eq_false] at check
  have obs := sve_taken_no_word H draw taken
  have top (real : Type) [SailReal real] :
      (__TopLevel (real := real) () : SailM Unit) (SveSiteExample.pending w) = .ok () t :=
    topLevel_eq_interruptEntry H.ready.cfg.debugOff draw taken
  obtain ⟨el,rec,off,cls,_,_,levels,level,receipt,_⟩ := gb10_sve_poll_receipt H mt taken
  obtain ⟨_,_,_,saved,_⟩ := receipt
  refine ⟨quiet,_,cq,_,aq,_,pc,rfl,Q,mq,fq,vq,reach,H,mt,view,obs,req,t,draw,taken,?_,?_,top⟩
  · rw [level]
    rcases levels with rfl | rfl | rfl <;> decide
  · rw [level]
    exact saved

end IsaWitness.Chip.GB10
end
