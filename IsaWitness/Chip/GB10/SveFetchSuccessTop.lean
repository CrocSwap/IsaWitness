/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTopComplete
public import IsaWitness.Chip.GB10.SveFetchSuccess
public import IsaWitness.Chip.GB10.SveReachFetch

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The initial word view and a non-interrupting draw suffice for the SVE
cycle. The decoder state and registry entry are produced by the proof. -/
theorem gb10_sve_fetch_success_top {real : Type} [SailReal real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) {req : InterruptReq} {s0 s1 : State}
    (hdraws : cycleDraws s = .ok req s0) (hpend : TakePendingInterrupts req s0 = .ok false s1)
    (aligned : s.regs._PC.toNat % 4 = 0) (mem : Mem.Store.MemPremises s) (q : Query)
    (view : fetchWord? s s.regs._PC = some q.word) (matched : MatchesChipFull gb10 s.regs) :
    (∃ sF sX drawn, ReachExec s sF sX drawn q.word ∧
      ∃ k, (decoder Empty).select q = some k ∧
        ∃ e, lookup inventory k = some e ∧ WordResult e q.word sX) ∧
    NoME (__TopLevel (real := real) ()) s := by
  obtain ⟨s4,drawn,rf⟩ := sve_reach_fetch H hdraws hpend
  obtain ⟨sF,sX,reach⟩ := sve_fetch_success H rf aligned view
  obtain ⟨result,clean⟩ := gb10_sve_top_complete (real := real) H reach mem q rfl matched
  exact ⟨⟨sF,sX,drawn,reach,result⟩,clean⟩

end IsaWitness.Chip.GB10
end
