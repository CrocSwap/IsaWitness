/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bLateTaken
public import IsaWitness.Chip.GB10.St1bPartialExit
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

/-- A sparse ST1B stores lane zero at VA 4094. Lane two reaches the
unmapped page. The completed byte persists through exception entry. -/
theorem gb10_sve_late_store {real : Type} [SailReal real]
    :
    ∃ (s final : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ s.regs._PC = 0#64 ∧
      fetchWord? s s.regs._PC = some 0xe400e000#32 ∧ cycleA64Word s = some 0xe400e000#32 ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      s.mem.get? 0x20ffe = some 0#8 ∧ final.mem.get? 0x20ffe = some 0xab#8 ∧
      final.mem = s.mem.insert 0x20ffe 0xab#8 ∧ final.mem ≠ s.mem ∧
      let el := final.regs.PSTATE.EL
      (el = EL1 ∨ el = EL2) ∧ final.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
      ∃ z, userEnd z = .ok () final ∧
      ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ) (d : EntryDraws),
        rec.exceptype = .Exception_DataAbort ∧
        AArch64_TakeException el rec s.regs._PC 0 before = .error (.User (.Error_ExceptionTaken ())) z ∧
        q.Reads el rec 0 before ∧ final.regs._PC = q.pc ∧
        final.regs.bank_BitVec_64 (esrOf el) = esrValue q rec ∧
        final.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d := by
  obtain ⟨s,sF,sX,drawn,H,_,matched,view,reach,pc,same,init,image⟩ :=
    SveLateExample.ready_pair 0xe400e000#32 (.inl rfl)
  obtain ⟨z,dec,_,_,orig,put,_⟩ := st1b_late_taken (real := real) H reach init matched pc view same image
  rw [← same] at orig put
  obtain ⟨obs,final,ok,done,last,updated,diff,level,saved,entry⟩ :=
    gb10_st1b_partial_exit H matched reach dec orig put (by decide)
  rw [same] at orig last diff
  exact ⟨s,final,_,_,H,matched,pc,view,obs,ok,orig,updated,last,diff,level,saved,z,done,entry⟩

end IsaWitness.Chip.GB10
end
