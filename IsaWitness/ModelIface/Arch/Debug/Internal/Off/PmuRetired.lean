/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.PmuRetired
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Pmu

/-! # `Arch.Debug.Internal.Off.PmuRetired`: proof of `ModelIface.Arch.PmuRetired.Facts` (CT0 O6).
Both sides by `drive_interface`; under `Debug.Off` no SPE sample is in flight, and the counter
loop keeps `FeatureImpl` (`pmu2_facts`), so the instruction-counter guard is false at its end. -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS IsaWitness.Std.Kit.StepRuntime
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.ModelIface.Arch.PmuRetired
namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.evalOpaqueCallees
  "ArmFull.Functions.SPEEvent,ArmFull.Functions.PMUEvent__2,\
ArmFull.Functions.IncrementInstructionCounter" in
drive_interface noIcnt_native, noIcnt_eq, noIcnt_spec :
  fun (s : State) (ev : BitVec 16) => pmuNoIcnt ev s

omit hMF in
private theorem resume_ok' {ε σ α β : Type} (k : α → EStateM ε σ β) (a : α) (s : σ) :
    resume k (.ok a s) = k a s := rfl

set_option maxHeartbeats 4000000 in
/-- `PMUEvent INST_RETIRED` runs as `pmuNoIcnt` without `FEAT_PMUv3_ICNTR`. -/
theorem pmuRetired_eqA (s : State) (hoff : Off s) (hu : UserCtx s)
    (hic : featureAt s.regs .FEAT_PMUv3_ICNTR = false) :
    PMUEvent PMU_EVENT_INST_RETIRED s = pmuNoIcnt PMU_EVENT_INST_RETIRED s := by
  have hi : s.regs.bank_Bool Bank_Bool.SPESampleInFlight = false := hoff.speIdle
  have h202 : s.regs.FeatureImpl[202] = false := hic
  rw [pmu_spec, noIcnt_spec]
  simp only [hi, Bool.false_eq_true, ↓reduceIte]
  refine Eq.trans ?_ (resume_ok' _ _ _).symm
  split
  · rfl
  split
  · simp [h202]
  have hf := PmuFacts.of_userCtx hu
  have key : ∀ (L L' : EStateM.Result (Sail.Error ArmFull.exception) State Unit)
      (F : Unit → State → EStateM.Result (Sail.Error ArmFull.exception) State Unit),
      (∀ u : State, factsOut u = factsOut s → F () u = EStateM.Result.ok () u) → L = L' →
      QRE (fun _ u => factsOut u = factsOut s ∧ PmuFacts u.regs) L →
      resume F (resume (fun v st => EStateM.Result.ok v st) L) =
        resume (fun v st => EStateM.Result.ok v st) L' := by
    rintro L _ F hF rfl ⟨b, u, rfl, hfo, -⟩
    cases b
    exact hF u hfo
  refine key _ _ _ (fun u hfo => ?_) rfl ?_
  · have hfe : u.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun x => x.2.1) hfo
    simp [hfe, h202]
  refine qre_loop _ ⟨rfl, hf⟩ (fun i m v t hp => ?_) (fun _ _ h => h)
  simp only [Membership.mem] at m
  try dsimp only at m
  try simp only [show (1:Int) > 0 from by decide, ite_true, Int.emod_one, and_true] at m
  obtain ⟨b, w, hr, -, hw⟩ := pmu2_quiet t PMU_EVENT_INST_RETIRED i hp.2 (by omega)
    (by have := hf.cnt; omega)
  have hc := pmu2_facts PMU_EVENT_INST_RETIRED 1 i t
  rw [hr] at hc ⊢
  exact ⟨_, w, rfl, hc.trans hp.1, hw⟩

end IsaWitness.Std.Debug.Off
