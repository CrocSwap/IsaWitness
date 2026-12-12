/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFetchFrame
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveRegistryFetchReady
public import IsaWitness.Chip.GB10.St1bBiSelectedEntry

import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open RegistryV2 RegistryV2.Sve Cycle Cycle.Proof
set_option autoImplicit false

theorem gb10_st1bBi_fetch_release {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (sel : (decoder Empty).select q = some st1bBiKey) (matched : MatchesChipFull gb10 s.regs) :
    (⟨st1bBiKey,st1bBi⟩ : Pattern model).active w q.floor ∧
    (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e w sX) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 w) sX ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 w) sX := by
  subst w
  obtain ⟨phase, ram, memX, invX⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready st1bBi (by decide) rfl H reach
  exact gb10_st1bBi_selected_entry q sX sel ready phase invX.1.1.2.1.2
    (sve_fetch_match H reach matched) ram memX invX

end IsaWitness.Chip.GB10
end
