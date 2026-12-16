/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleMid

/-!
# `Release.TwoRun.CycleRetired`: the retired-instruction PMU step (C6 b2.3)

`retired_spair`: `PMUEvent PMU_EVENT_INST_RETIRED` (after the form, in `userBody`) pairs with
itself, like `userMid`'s `PMU_EVENT_INST_SPEC` step: it is `Debug.Quiet` with debug off at EL0
(`pmu_quiet`), nothing public overlaps `CycleAmbient`, and the OPEN premise `QuietChoicePair`
covers its draws. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
set_option autoImplicit false

theorem retired_spair [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hP : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {er : Event → Event} {S Se : SLab}
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hamb : ∀ l ∈ S.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinvQ : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hpmu : QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED)) :
    SPairM er S Se S Eq (PMUEvent PMU_EVENT_INST_RETIRED) (PMUEvent PMU_EVENT_INST_RETIRED) :=
  quiet_spair (fun u hu => hP.pmu_quiet u (hoff u hu) (huser u hu) _) hamb hinvQ hpmu

end IsaWitness.Release.TwoRun
