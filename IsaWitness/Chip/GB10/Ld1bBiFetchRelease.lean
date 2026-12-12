/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiSelectedEntry
public import IsaWitness.Chip.GB10.SveFetchFrame
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveRegistryFetchReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1500000

public theorem gb10_ld1bBi_fetch_release {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w) (mem : Mem.Store.MemPremises s)
    (q : Query) (eq : q.word = w) (sel : (decoder Empty).select q = some ld1bBiKey)
    (matched : MatchesChipFull gb10 s.regs) :
    (⟨ld1bBiKey,ld1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e q.word sX) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 w) sX ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 w) sX := by
  subst w
  obtain ⟨phase,ram,memory,inv⟩ := sve_fetch_frame H reach mem
  exact gb10_ld1bBi_selected_entry q sX sel (sve_fetch_ready ld1bBi (by decide) rfl H reach)
    phase inv.1.1.2.1.2 (sve_fetch_match H reach matched) ram memory inv

end IsaWitness.Chip.GB10
