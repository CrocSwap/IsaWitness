/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTopComplete
import all IsaWitness.Std.Cycle.Proof.S3UndefinedV2
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Undefined instruction entry runs after the decoder, bypasses userEnd
and leaves EL0. The target level follows from the exception receipt. -/
theorem gb10_sve_undefined_level {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs)
    {z final : State}
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) final) :
    final.regs.PSTATE.EL ≠ EL0 := by
  obtain ⟨_,out,_⟩ := gb10_sve_fetch_release (real := real) H reach mem q eq matched
  have phase := out.2.2
  rw [ran] at phase
  have live : CycleExecReady z := phase
  obtain ⟨cfg,kernel⟩ := gb10_sve_fetch_handler H reach mem q eq matched _ z ran rfl
  obtain ⟨u,actual,⟨el,_,_,_,levels,_,target,_⟩,_⟩ :=
    undefined_entryV2 z live cfg kernel drawn.1 drawn.2 (.Error_Undefined ()) rfl
  rw [entry] at actual
  cases actual
  rw [target]
  rcases levels with rfl | rfl | rfl <;> decide

end IsaWitness.Chip.GB10
end
