/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Premises
public import IsaWitness.Cycle.Proof.L6.L5C.SeeProjectionCore

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.L6.L5C
namespace IsaWitness.Cycle.Proof.L6.L1
set_option autoImplicit false

/-- Reset value of the Sail `SEE` decoder latch (`-1`). -/
def seeResetValue : Int := -1

/-- State obtained by resetting `Register.SEE` to `-1` at a cycle boundary. -/
def resetSeeState (s : State) : State :=
  { s with regs := Register.SEE.set seeResetValue s.regs }

theorem resetSeeState_see (s : State) : Register.SEE.get (resetSeeState s).regs = -1 := rfl

theorem resetSeeState_el (s : State) : (resetSeeState s).regs.PSTATE.EL = s.regs.PSTATE.EL := rfl

theorem resetSeeState_nRW (s : State) :
    (resetSeeState s).regs.PSTATE.nRW = s.regs.PSTATE.nRW := rfl

theorem resetSeeState_pc (s : State) : (resetSeeState s).regs._PC = s.regs._PC := rfl

theorem resetSeeState_mem (s : State) : (resetSeeState s).mem = s.mem := rfl

theorem resetSeeState_projRegs (s : State) : projRegs (resetSeeState s) = projRegs s :=
  projRegs_set_see s seeResetValue

/-- State facts before the boundary `SEE` reset (`ResetRun`). -/
structure RunStatePremises (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0
  hacc : ∃ acc, ifetchAcc s = some acc
  hnoReset : BttNotReset s.regs
  hnoIllegal : s.regs.PSTATE.IL = 0#1

/-- **D306 `ResetRun`**: the next cycle starts with the `SEE` latch reset (`< 0`), preserving
all `RunPremises` fields. -/
theorem runPremises_of_state_reset (t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (st : RunStatePremises t) (ha : ifetchAcc t = some acc)
    (haccReset : ifetchAcc (resetSeeState t) = ifetchAcc t)
    (ht : FetchTranslationOutcome (resetSeeState t) t.regs._PC c acc)
    (hr : (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true)
      t.regs._PC).residuals = []) :
    RunPremises (resetSeeState t) c acc :=
  ⟨st.el0, st.aarch64, by rw [resetSeeState_see]; decide, st.noTx,
    haccReset.trans ha, ht, hr, st.hnoReset, st.hnoIllegal⟩

end IsaWitness.Cycle.Proof.L6.L1
