/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- The cycle records just the completed byte at 4094. The failing
access at 4096 reports a lower-EL data abort and preserves GPRs. -/
theorem gb10_sve_late_write_complete {real : Type} [SailReal real] :
    ∃ (s final : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ s.regs._PC = 0#64 ∧
      cycleA64Word s = some 0xe400e000#32 ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      EventsPrefix s final ∧ dataVATraceV3 (eventDelta s final) = [(some 4094,1,true)] ∧
      final.regs.gpr = s.regs.gpr ∧
      final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = 0#64 ∧
      final.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf final.regs.PSTATE.EL) = 4096#64 ∧
      ((Release.Boundary.entryEsr final).toNat >>> 26) % 64 = 0x24 ∧
      s.mem.get? 0x20ffe = some 0#8 ∧ final.mem = s.mem.insert 0x20ffe 0xab#8 ∧
      ∃ drawn sF sX z a, ReachExec s sF sX drawn 0xe400e000#32 ∧
        a.acctype = .AccessType_SVE ∧ a.write = true ∧ a.read = false ∧
        SveAbortTrace 4096#64 a (Register.SEE.set st1bBi.seeIndex sX.regs) z ∧
        userEnd z = .ok () final ∧
        ∃ (before : State) (rec : ExceptionRecord), rec.exceptype = .Exception_DataAbort ∧
          Iesb.Receipt Iesb.entrySub final.regs.PSTATE.EL rec 0#64 0 before z ∧
          (Release.Boundary.entryEsr final).getLsbD 6 = rec.syndrome.getLsbD 6 := by
  obtain ⟨s,sF,sX,drawn,H,_,matched,view,reach,pc,same,init,image⟩ :=
    SveLateExample.ready_pair 0xe400e000#32 (.inl rfl)
  obtain ⟨z,dec,_,_,orig,put,_,⟨a,ty,wr,rd,trace⟩,pre,tr⟩ :=
    st1b_late_taken_trace (real := real) H reach init matched pc view same image
  obtain ⟨obs,ep,final,ok,done,last,_⟩ := gb10_st1bBi_late_exit H reach matched dec
  let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
  obtain ⟨events,eq,gpr,saved,far,ec,receipt⟩ :=
    sve_late_receipt H matched reach pc view p (by simp [patterns,p]) (by decide +kernel) dec trace ty pre ep done
  exact ⟨s,final,_,_,H,matched,pc,obs,ok,events,eq.trans tr,gpr,saved,far,ec,
    orig,last.trans put,drawn,sF,sX,z,a,reach,ty,wr,rd,trace,done,receipt⟩

end IsaWitness.Chip.GB10
end
