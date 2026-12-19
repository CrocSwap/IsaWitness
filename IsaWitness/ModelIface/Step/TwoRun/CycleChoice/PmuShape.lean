/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- `PMUEvent ev` without the `FEAT_PMUv3_ICNTR` instruction-counter tail (the INST_SPEC shape
of `pmuInstSpec_eq`, any event). -/
noncomputable def pmuShape (ev : BitVec 16) : SailM Unit := do
  let _ ← (do
    if ← readReg Register.SPESampleInFlight then SPEEvent ev
    else pure () : SailM Unit)
  let disabled ← (do
    let pmcr ← readReg Register.PMCR_EL0
    if _get_PMCR_EL0_Type_E pmcr == 0#1 then
      let mdcr ← readReg Register.MDCR_EL2
      pure (_get_MDCR_EL2_Type_HPME mdcr == 0#1)
    else pure false : SailM Bool)
  if disabled then pure () else
    let counters ← GetNumEventCounters ()
    if counters != 0 then
      let mut u := ()
      for i in [0:counters - 1:1]i do
        let () := u
        u ← PMUEvent__2 ev 1 i
      pure u
    else pure ()

end IsaWitness.ModelIface.Step.TwoRun
