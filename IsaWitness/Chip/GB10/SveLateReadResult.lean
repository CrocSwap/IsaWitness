/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Chip.GB10.Ld1bLateTaken
public import IsaWitness.Chip.GB10.Ld1bLateExit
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

/-- With the sparse predicate and the same base, the load reaches its
exception handler with memory unchanged throughout the cycle. -/
theorem gb10_sve_late_load {real : Type} [SailReal real] :
    ∃ (s final : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ s.regs._PC = 0#64 ∧
      fetchWord? s s.regs._PC = some 0xa400a000#32 ∧ cycleA64Word s = some 0xa400a000#32 ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      final.regs.PSTATE.EL ≠ EL0 ∧ final.mem = s.mem ∧
      ∃ drawn sF sX z, ReachExec s sF sX drawn 0xa400a000#32 ∧ sX.mem = s.mem ∧
        (__DecodeExecute (real := real) .__A64 0xa400a000#32 : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧ z.mem = sX.mem ∧ userEnd z = .ok () final := by
  obtain ⟨s,sF,sX,drawn,H,_,matched,view,reach,pc,same,init,image⟩ :=
    SveLateExample.ready_pair 0xa400a000#32 (.inr rfl)
  obtain ⟨z,kept,fault⟩ := ld1b_late_taken H reach matched init (same.trans image)
  have dec := fault real
  obtain ⟨obs,_,final,ok,done,last,_⟩ := gb10_ld1bBi_late_exit H reach matched dec
  refine ⟨s,final,_,_,H,matched,pc,view,obs,ok,?_,last.trans (kept.trans same),
    drawn,sF,sX,z,reach,same,dec,kept,done⟩
  intro user
  let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  obtain ⟨_,_,_,_,other,_,_,_,retired,_⟩ :=
    (gb10_sve_word_iff H matched (by rw [pc]; rfl) view p (by simp [patterns,p]) (by decide +kernel) ok).1.mp user
  rw [← same_decode reach other,dec] at retired
  cases retired

end IsaWitness.Chip.GB10
end
