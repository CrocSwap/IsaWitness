/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTopComplete
public import IsaWitness.Chip.GB10.SveTopNoSError

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The same fetched SVE instruction supports the inventory result and
excludes model errors and SError over the whole cycle. -/
theorem gb10_sve_top_safe {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs) :
    (∃ k, (decoder Empty).select q = some k ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
    NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s := by
  obtain ⟨word,good⟩ := gb10_sve_top_complete (real := real) H reach mem q eq matched
  obtain ⟨_,out,clean,_⟩ := gb10_sve_fetch_release (real := real) H reach mem q eq matched
  have frame := gb10_sve_fetch_handler (real := real) H reach mem q eq matched
  refine ⟨word,good,sve_top_noSError reach H.ready.cfg.debugOff ?_⟩
  exact sve_body_noSError drawn out clean fun ex t ran nt phase =>
    (sve_handler_ready drawn out frame ex t ran nt phase).2

end IsaWitness.Chip.GB10
end
