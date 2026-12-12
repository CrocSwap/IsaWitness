/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrSelectedEntry
public import IsaWitness.Chip.GB10.SveFetchFrame
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveRegistryFetchReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000

public theorem gb10_ld1bBr_fetch_release {real : Type} [SailReal real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w) (mem : Mem.Store.MemPremises s)
    (q : Query) (eq : q.word = w) (sel : (decoder Empty).select q = some ld1bBrKey)
    (matched : MatchesChipFull gb10 s.regs) :
    (⟨ld1bBrKey,ld1bBr⟩ : Pattern model).active w q.floor ∧
    (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e w sX) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 w) sX ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 w) sX := by
  obtain ⟨phase,ram,mp,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
  rw [← eq]
  exact gb10_ld1bBr_selected_entry q sX sel ready phase inv.1.1.2.1.2
    (sve_fetch_match H reach matched) ram mp inv

end IsaWitness.Chip.GB10
