module
public import IsaWitness.Std.Release.Premises.ResetFetch
public import IsaWitness.Std.Release.Premises.Defs
public import IsaWitness.Std.Release.Setup.Internal.SeeResetPerInstruction
import all IsaWitness.Std.UserView.SeeResetPerInstructionDefs
import all IsaWitness.Std.Release.Premises.Defs
import all IsaWitness.Std.Cycle.Defs.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
set_option autoImplicit false

namespace IsaWitness.Std.Release


-- CORE: resetting the decoder latch leaves the translation, memory and all alternatives unchanged.
public theorem fetchTranslationOutcome_reset {s : State} {pc : BitVec 64} {c : Translate.Cfg}
    {acc : AccessDescriptor} (h : FetchTranslationOutcome s pc c acc) :
    FetchTranslationOutcome (resetSeeState s) pc c acc := by
  cases h with
  | mapped scope mem ok =>
    exact .mapped (SeeScope.inScope_See seeResetValue scope) (SeeScope.memPremises_See seeResetValue mem) ok
  | fault k l scope mem fault =>
    exact .fault k l (SeeScope.inScope_See seeResetValue scope) (SeeScope.memPremises_See seeResetValue mem) fault


/-- State facts before the boundary reset. Translation at the successor PC is supplied separately. -/
public structure RunStatePremises (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0
  hacc : ∃ acc, ifetchAcc s = some acc
  hnoReset : BttNotReset s.regs
  hnoIllegal : s.regs.PSTATE.IL = 0#1

/-- D306. The next cycle starts with the latch reset, including when the next fetch faults. -/
public theorem RunPremises.of_state_reset (t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (st : RunStatePremises t) (ha : ifetchAcc t = some acc)
    (ht : FetchTranslationOutcome t t.regs._PC c acc)
    (hr : (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true) t.regs._PC).residuals = []) :
    RunPremises (resetSeeState t) c acc :=
  ⟨st.el0, st.aarch64, by rw [resetSeeState_see, seeResetValue_eq]; decide, st.noTx,
    (SeeScope.ifetchAcc_reset t).trans ha, fetchTranslationOutcome_reset ht, hr, st.hnoReset, st.hnoIllegal⟩

end IsaWitness.Std.Release

