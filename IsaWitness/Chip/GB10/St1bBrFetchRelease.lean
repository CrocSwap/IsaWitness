/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrSelectedEntry
public import IsaWitness.Chip.GB10.SveRegistryFetchReady
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem gb10_st1bBr_fetch_release {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (sel : (decoder Empty).select q = some st1bBrKey)
    (matched : MatchesChipFull gb10 s.regs) :
    (⟨st1bBrKey,st1bBr⟩ : Pattern model).active w q.floor ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e w sX) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 w) sX ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 w) sX := by
  subst w
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  exact gb10_st1bBr_selected_entry q sX sel (sve_fetch_ready st1bBr (by decide) rfl H reach)
    phase inv.1.1.2.1.2 (sve_fetch_match H reach matched) ram access inv

end IsaWitness.Chip.GB10
end
