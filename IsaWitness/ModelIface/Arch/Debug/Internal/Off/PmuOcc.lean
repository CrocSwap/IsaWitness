/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S10P01
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Pmu
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuCounter
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuFrames
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuIcnt
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk
@[expose] public noncomputable section
/-!
# IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuOcc

`PMUEvent` keeps `choiceOcc` under `Debug.Off`, `Debug.UserCtx` and no `FEAT_PMUv3_ICNTR`
(`pmu_quietOcc`), the `choiceOcc` companion of `Debug.Off.pmu_quiet` (`choiceState`). Built from
the same driven source tree (`pmu_spec`) and leaf lemmas. Exported through `Arch.Export.PmuOcc`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
section PmuOccSec
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open IsaWitness.Std.Kit.Closure.CS IsaWitness.Std.Kit.StepRuntime
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

/-! # `PMUEvent` keeps `choiceOcc` under `Off`, `UserCtx` and no `FEAT_PMUv3_ICNTR` (CT0 T6(3) G4)

`pmu_quiet` keeps `choiceState` (through `CsKeep`); this file adds `choiceOcc`, which only
`occLabel` writes. `PMUEvent__2` and `SPEEvent` keep it on every result (`pmu2_occ`, `spe_occ`,
checked from source). `IncrementInstructionCounter` does not: its `CountPMUEvents` draws at labels
530-533. It runs only for `INST_RETIRED` with `FEAT_PMUv3_ICNTR`, which `hic` excludes.
-/

/-- `choiceOcc`, as a projection. -/
def occOut (s : State) := s.choiceOcc

section
set_option maxHeartbeats 8000000
source_projection_frame pmu2_occ : fun (ev : BitVec 16) (n idx : Int) =>
  PMUEvent__2 ev n idx using occOut
end

/-- The loop invariant: `QuietAt`, unchanged `choiceOcc`, unchanged `FeatureImpl`. -/
def QuietOcc (s t : State) : Prop :=
  QuietAt s t ∧ t.choiceOcc = s.choiceOcc ∧ t.regs.FeatureImpl = s.regs.FeatureImpl

theorem quietOcc_refl (s : State) : QuietOcc s s := ⟨quietAt_refl s, rfl, rfl⟩

theorem quietOcc_trans {s u v : State} (h1 : QuietOcc s u) (h2 : QuietOcc u v) : QuietOcc s v :=
  ⟨quietAt_trans h1.1 h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem pmu2_quietOcc (u : State) (ev : BitVec 16) (idx : Int) (hf : PmuFacts u.regs)
    (hi0 : 0 ≤ idx) (hi : idx < 31) :
    QRE (fun _ v => QuietOcc u v ∧ PmuFacts v.regs) (PMUEvent__2 ev 1 idx u) := by
  obtain ⟨b, v, hr, -⟩ := pmu2_ok u ev idx hf hi0 hi
  have ha := pmu2_amb ev 1 idx u
  have hm := pmu2_mem ev 1 idx u
  have hc := pmu2_facts ev 1 idx u
  have ho := pmu2_occ ev 1 idx u
  rw [hr] at ha hm hc ho
  exact ⟨b, v, hr, ⟨quietAt_of_frames ha hm, ho, congrArg (fun x => x.2.1) hc⟩,
    PmuFacts.congr hc hf⟩

set_option maxHeartbeats 4000000 in
/-- Under `Off`, `UserCtx` and no `FEAT_PMUv3_ICNTR`, `PMUEvent ev` succeeds and keeps
`choiceState` and `choiceOcc` (and is `Quiet`). -/
theorem pmu_quietOcc (s : State) (h : Off s) (hu : UserCtx s)
    (hic : s.regs.FeatureImpl[202] = false) (ev : BitVec 16) :
    QRE (fun _ t => QuietOcc s t) (PMUEvent ev s) := by
  have hf := PmuFacts.of_userCtx hu
  have hi : s.regs.bank_Bool Bank_Bool.SPESampleInFlight = false := h.speIdle
  have hr := pmu_spec s ev
  simp only [hi, Bool.false_eq_true, ↓reduceIte] at hr
  rw [hr]
  repeat' (first
    | with_reducible apply qre_resume_e
    | with_reducible apply qre_resume
    | (with_reducible apply qre_ite <;> intro hc)
    | (refine qre_loop (fun u => QuietOcc s u ∧ PmuFacts u.regs) ⟨quietOcc_refl s, hf⟩
         (fun i m v u hq => ?_) (fun b u hq => ?_)
       all_goals (try simp only [Membership.mem] at m)
       all_goals (try dsimp only at m)
       all_goals (try simp only [show (1:Int) > 0 from by decide, ite_true, Int.sub_zero,
         Int.emod_one, and_true] at m))
    | (with_reducible apply qre_ok; try dsimp only))
  all_goals try exact quietOcc_refl s
  all_goals try exact hq.1
  all_goals try (refine qre_mono
                   (pmu2_quietOcc u ev i hq.2 (by omega) (by have := hf.cnt; omega)) ?_
                 intro _ v hv; exact qre_ok ⟨quietOcc_trans hq.1 hv.1, hv.2⟩)
  all_goals try (exfalso; have h1 := hc.2.1; rw [hic] at h1; exact Bool.false_ne_true h1)
  all_goals
    apply qre_resume
    apply qre_resume
    refine qre_loop (fun u => QuietOcc s u ∧ PmuFacts u.regs) ⟨quietOcc_refl s, hf⟩
      (fun i m v u hq => ?_) (fun b u hq => ?_)
    · simp only [Membership.mem] at m
      try dsimp only at m
      try simp only [show (1:Int) > 0 from by decide, ite_true, Int.emod_one, and_true] at m
      apply qre_resume
      refine qre_mono (pmu2_quietOcc u ev i hq.2 (by omega) (by have := hf.cnt; omega)) ?_
      intro _ v hv
      exact qre_ok ⟨quietOcc_trans hq.1 hv.1, hv.2⟩
    · apply qre_ok
      try dsimp only
      apply qre_ite
      · intro hc
        exfalso
        have h1 := hc.2.1
        rw [hq.1.2.2, hic] at h1
        exact Bool.false_ne_true h1
      · intro _
        exact qre_ok hq.1

end IsaWitness.Std.Debug.Off
end PmuOccSec
end
