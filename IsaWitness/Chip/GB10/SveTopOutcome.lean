/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTopComplete
public import IsaWitness.Chip.GB10.SveRetireOrTaken

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Decoder success forces retirement in the same cycle, including the
retired-instruction PMU event and user-mode epilogue. -/
theorem gb10_sve_top_retired {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs) {t : State}
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t) :
    ∃ u final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final := by
  obtain ⟨_,out,clean,_⟩ := gb10_sve_fetch_release (real := real) H reach mem q eq matched
  obtain ⟨final,ok,result⟩ := sve_retire_or_taken reach H.ready.cfg.debugOff out clean
    (fun _ _ bad _ => by rw [ran] at bad; cases bad)
  rcases result with ⟨t',u,step,event,done⟩ | ⟨_,_,bad,_⟩
  · rw [ran] at step
    cases step
    exact ⟨u,final,ok,event,done⟩
  · rw [ran] at bad
    cases bad

end IsaWitness.Chip.GB10
end
