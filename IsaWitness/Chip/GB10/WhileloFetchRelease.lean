/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloSelectedRelease
public import IsaWitness.Chip.GB10.SveFetchFrame
import IsaWitness.Chip.GB10.SveFetchMatch
import IsaWitness.Chip.GB10.SveRegistryFetchReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Defs.ExecFrame

namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 16000

/-- The selected WHILELO word runs in the actual post-fetch state. -/
public theorem gb10_whilelo_fetch_release {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (sel : (decoder Empty).select q = some whileloKey) (matched : MatchesChipFull gb10 s.regs) :
    (⟨whileloKey,whilelo⟩ : Pattern model).active w q.floor ∧
    (∃ e, lookup inventory whileloKey = some e ∧ WordResult e w sX) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 w) sX ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 w) sX := by
  subst w
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  exact gb10_whilelo_selected_release q sX sel (sve_fetch_ready whilelo (by decide) rfl H reach)
    phase inv.1.1.2.1.2 (sve_fetch_match H reach matched)

end IsaWitness.Chip.GB10
