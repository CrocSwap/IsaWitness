/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.SeeProjectionCore
public import IsaWitness.Release.Export.Assumptions.Premises

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Release.Export.Assumptions
namespace IsaWitness.Release.Export.Proof.Entry
open IsaWitness.Cycle.Proof.User.Entry
set_option autoImplicit false

/-- State facts before the boundary `SEE` reset (`ResetRun`). -/
structure RunStatePremises (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0
  hacc : ∃ acc, ifetchAcc s = some acc
  hnoReset : BttNotReset s.regs
  hnoIllegal : s.regs.PSTATE.IL = 0#1

end IsaWitness.Release.Export.Proof.Entry
