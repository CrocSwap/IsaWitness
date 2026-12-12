/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTopSafe
public import IsaWitness.Chip.GB10.SveTopBtt
public import IsaWitness.Chip.GB10.SveFetchBytes
public import IsaWitness.Chip.GB10.SveLibcSelect

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- A mapped witness for the instruction word. The inventory site identifies
the word and key, while the witness may fetch at a different address. -/
abbrev SveStageOneSat (w : BitVec 32) (k : Key model) : Prop :=
  ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
    SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
    fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
    (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
    ∀ (real : Type) [SailReal real],
      NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s ∧
      KeepsBtt (__TopLevel (real := real) ()) s

theorem sve_stage_one_of_reach (w : BitVec 32) (k : Key model) (q : Query)
    (eq : q.word = w) (sel : (decoder Empty).select q = some k)
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} (H : SveFetchHyp s c acc)
    (mem : Mem.Store.MemPremises s) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w) : SveStageOneSat w k := by
  obtain ⟨view,_,key,hk,_,result⟩ := sve_fetch_bytes H reach q eq
  have same := Option.some.inj (hk.symm.trans sel)
  refine ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,same ▸ result,?_⟩
  intro real _
  obtain ⟨_,good,clean⟩ := gb10_sve_top_safe (real := real) H reach mem q eq matched
  exact ⟨good,clean,gb10_sve_top_btt H reach mem q eq matched⟩

end IsaWitness.Chip.GB10
end
