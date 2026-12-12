/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneOutcome
public import IsaWitness.Chip.GB10.SveReachObserved
public import IsaWitness.Chip.GB10.SvePatternMemory
public import IsaWitness.Chip.GB10.SveWordIff
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOnePreempt
public import IsaWitness.Chip.GB10.SveEndMemory
public import IsaWitness.Chip.GB10.SveTakenReady
public import IsaWitness.Chip.GB10.SveUndefinedTrace
import IsaWitness.Chip.GB10.SveCountAccessMem
import IsaWitness.Chip.GB10.DupErrorMemory
import IsaWitness.Chip.GB10.PtrueErrorMemory
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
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

/-- A taken exception from the reached LD1B decoder runs the epilogue
with exactly the memory left by the faulting instruction. -/
theorem gb10_ld1bBi_late_exit {real : Type} [SailReal real]
    {s sF sX z : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn 0xa400a000#32)
    (matched : MatchesChipFull gb10 s.regs)
    (dec : (__DecodeExecute (real := real) .__A64 0xa400a000#32 : SailM Unit) sX =
      .error (.User (.Error_ExceptionTaken ())) z) :
    cycleA64Word s = some 0xa400a000#32 ∧ CycleEpilogueReady z ∧
      ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        userEnd z = .ok () final ∧ final.mem = z.mem ∧ final.tags = z.tags := by
  let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  obtain ⟨q,eq,_⟩ := sve_fetch_query 0xa400a000#32 p (by simp [patterns,p]) (by decide +kernel)
  have ready := sve_taken_ready H reach q eq matched dec
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨final,ok,result⟩ := gb10_sve_top_outcome (real := real) H reach mem q eq matched
  refine ⟨sve_reach_observed H reach,ready,final,ok,?_⟩
  rcases result with ⟨_,_,ran,_⟩ | ⟨_,_,ran,path⟩
  · rw [dec] at ran
    cases ran
  rw [dec] at ran
  cases ran
  rcases path with ⟨_,done⟩ | ⟨bad,_⟩
  · exact ⟨done,sve_end_memory ready done⟩
  · cases bad

end IsaWitness.Chip.GB10
end
