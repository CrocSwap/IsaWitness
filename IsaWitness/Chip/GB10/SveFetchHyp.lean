/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3HypDefs

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Cycle entry and fetch assumptions independent of instruction classification. -/
public structure SveFetchHyp (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  ready : UserReadyCycle s
  hacc : ifetchAcc s = some acc
  tr : FetchTranslationOutcome s s.regs._PC c acc
  noResidual : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).residuals = []
  noStep : s.regs.PSTATE.SS = 0#1
  hnoReset : BttNotReset s.regs
  hnoIllegal : s.regs.PSTATE.IL = 0#1
  syncCfg : CycleSynchronousEntryConfig s.regs
  nonSecure : NonSecureCycle s.regs
  hdataBacked : DataMemoryBacked s

end IsaWitness.Chip.GB10
