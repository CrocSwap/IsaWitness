/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import ArmFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Core.Interface.Model

/-!
# [F] `ModelIface.Arch.PmuRetired`: `PMUEvent INST_RETIRED` without the instruction counter (CT0 O6)

`PMUEvent ev` ends with `IncrementInstructionCounter` when `ev = INST_RETIRED` and
`FEAT_PMUv3_ICNTR` is implemented; that call branches on `PMICNTR_EL0` (a `CycleAmbient`
counter). `pmuNoIcnt ev` is `PMUEvent ev` without that tail (for any other event the two are
equal as programs). `Facts.pmuRetired_eq`: with `Debug.Off`, `Debug.UserCtx` and
`FEAT_PMUv3_ICNTR` not implemented (GB10), `PMUEvent INST_RETIRED` runs as `pmuNoIcnt`.

Proved instance in `ModelIface.Arch.Export.PmuRetired`; not a model assumption.
-/

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Arch.PmuRetired
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- `PMUEvent ev` without the `FEAT_PMUv3_ICNTR` instruction-counter tail. -/
def pmuNoIcnt (ev : BitVec 16) : SailM Unit := do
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

/-- `PMUEvent INST_RETIRED` runs as `pmuNoIcnt` without `FEAT_PMUv3_ICNTR`. -/
class Facts [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  pmuRetired_eq : ∀ (s : State), Debug.Off s → Debug.UserCtx s →
    featureAt s.regs .FEAT_PMUv3_ICNTR = false →
    PMUEvent PMU_EVENT_INST_RETIRED s = pmuNoIcnt PMU_EVENT_INST_RETIRED s

end IsaWitness.ModelIface.Arch.PmuRetired
