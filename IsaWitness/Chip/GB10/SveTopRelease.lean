/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFetchRelease
public import IsaWitness.Chip.GB10.SveHandlerReady
public import IsaWitness.Chip.GB10.SveBodySError
public import IsaWitness.Chip.GB10.SveReachTop

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Full top-level model-error exclusion on a reached SVE word. The only
decoder frame needed here concerns undefined and unpredictable errors. -/
theorem gb10_sve_top_release {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs)
    (frame : ∀ ex t, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) t →
      (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true →
      CycleSynchronousEntryConfig t.regs ∧ KernelMaintainedCfg t.regs) :
    (∃ k, (decoder Empty).select q = some k ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
    NoME (__TopLevel (real := real) ()) s := by
  obtain ⟨word,out,clean,_⟩ := gb10_sve_fetch_release (real := real) H reach mem q eq matched
  have handler := sve_handler_ready drawn out frame
  refine ⟨word,sve_reach_top reach H.ready.cfg.debugOff ?_ ?_⟩
  · exact sve_cycle_post drawn out clean fun ex t ran nt phase =>
      let h := handler ex t ran nt phase
      ⟨h.1,h.2.2⟩
  · exact sve_body_noSError drawn out clean fun ex t ran nt phase => (handler ex t ran nt phase).2

end IsaWitness.Chip.GB10
end
