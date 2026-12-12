/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFetchFrame
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveRegistryFetchReady
public import IsaWitness.Chip.GB10.PtrueSelectedRelease
public import IsaWitness.Chip.GB10.SveCntdTerminal

import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open RegistryV2 RegistryV2.Sve Cycle Cycle.Proof
set_option autoImplicit false

theorem gb10_ptrue_fetch_release {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (sel : (decoder Empty).select q = some ptrueKey) (matched : MatchesChipFull gb10 s.regs) :
    (⟨ptrueKey,ptrue⟩ : Pattern model).active w q.floor ∧
    (∃ e, lookup inventory ptrueKey = some e ∧ WordResult e w sX) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 w) sX ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 w) sX := by
  subst w
  obtain ⟨phase, _, _, invX⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready ptrue (by decide) rfl H reach
  obtain ⟨active,result,out,nome,btt⟩ := gb10_ptrue_selected_release (real := real) q sX sel
    ready phase invX.1.1.2.1.2 (sve_fetch_match H reach matched)
  exact ⟨active,result,out,⟨nome,out.2.1⟩,btt⟩

end IsaWitness.Chip.GB10
end
