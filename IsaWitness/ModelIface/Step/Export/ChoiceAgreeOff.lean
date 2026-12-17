/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleChoice
public import IsaWitness.Base.Interface.FormSchema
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
/-!
# `ModelIface.Step.ChoiceAgreeOff`: choice/occ frames over configuration reads (CT0 T6(3) G4)

The `TwoRun.CycleChoice` frames (`takePending_false_choice_agree`, `pmuInstSpec_choice_agree`,
`spePre_choice_agree`, `pmuInstRetired_choice_agree`) assume `Agree pollLocs` or `Agree midLocs`,
which list `CycleAmbient` values (`_EDSCR`, `PMUEventAccumulator`, the SPE sample registers) and
`PSTATE` flags. The frames here assume agreement only on `ctlReads`: configuration and enable
registers, disjoint from `CycleAmbient`, from the `PSTATE` flags other than `EL`/`nRW`, and from
the general-purpose registers (`ctlReads_disj_*`, by `decide`).

An ambient register that is read only to be rewritten (`PMUEventAccumulator += incr`) is handled
by `actionRequires_rmw`: a read-read-write block of one register satisfies `ActionRequires R` for
every `R`, since its value reaches only the register itself.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg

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

namespace IsaWitness.ModelIface.Step.ChoiceAgreeOff
set_option autoImplicit false

/-- Configuration and enable registers read by the interrupt poll, the PMU event update and the
SPE pre-execution query at EL0 with debug and profiling off. `__GIC_Pending` is environment input:
the arrival of an interrupt is public (reviewer-2). No `CycleAmbient` location, no `PSTATE` flag
other than `EL`/`nRW`, no general-purpose or SIMD register, no counter or sample value and no
address is listed (`ctlReads_disj_*`). -/
@[expose] def ctlReads : List Loc :=
  [.field .FeatureImpl, .bBitVec_32 .SCR, .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
    .pstate .EL, .pstate .nRW, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
    .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .MDCCSR_EL0, .bBitVec_32 ._HCR, .bBitVec_64 .HCRX_EL2,
    .bOption_InterruptID .__GIC_Pending, .bBitVec_64 .MDCR_EL2, .bBitVec_64 .MDCR_EL3,
    .bBitVec_64 .PMCR_EL0, .bInt .NUM_PMU_COUNTERS, .bVector_BitVec_64_32 .PMEVTYPER_EL0,
    .bVector_BitVec_32_31 ._PMEVTYPER, .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2,
    .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3,
    .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMBSR_EL1, .bBitVec_64 .PMSCR_EL1,
    .bBitVec_64 .PMSCR_EL2, .bBitVec_64 .PMSIDR_EL1]

/-- No `ctlReads` location overlaps a `CycleAmbient` location. -/
theorem ctlReads_disj_ambient : ∀ l ∈ CycleAmbient, ∀ w ∈ ctlReads, w.overlaps l = false := by
  decide

/-- No `ctlReads` location overlaps a `PSTATE` location other than `EL` and `nRW` (`.nzcv` is the
whole register). -/
theorem ctlReads_disj_pstate :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs.filter
        (fun l => l != .pstate .EL && l != .pstate .nRW),
      ∀ w ∈ ctlReads, w.overlaps l = false ∧ l.overlaps w = false := by
  decide

/-- No `ctlReads` location overlaps a general-purpose register. -/
theorem ctlReads_disj_gpr : ∀ l ∈ (List.finRange 31).map Loc.gpr, ∀ w ∈ ctlReads,
    w.overlaps l = false := by
  decide

/-- No `ctlReads` location overlaps a SIMD/SVE register (`Z`, its `V` view, `P`). -/
theorem ctlReads_disj_simd :
    (∀ l ∈ (List.finRange 32).map Loc.z, ∀ w ∈ ctlReads, w.overlaps l = false) ∧
    (∀ l ∈ (List.finRange 32).map Loc.vlow, ∀ w ∈ ctlReads, w.overlaps l = false) ∧
    (∀ l ∈ (List.finRange 16).map Loc.p, ∀ w ∈ ctlReads, w.overlaps l = false) := by
  decide

/-- `_EDSCR` (debug status, in `CycleAmbient`) is not in `ctlReads`. -/
theorem edscr_not_ctlReads : Loc.bBitVec_32 ._EDSCR ∉ ctlReads := by decide

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- A read-read-write block of one register satisfies `ActionRequires R` for every `R`: the values
read reach only the register written. -/
theorem actionRequires_rmw {α : Type} (R : List Loc) (dst : Loc) (r : RegisterRef Regs α)
    (g : α → α → α)
    (unique : ∀ l, overlap dst l = true → l = dst)
    (hget : ∀ a b : Regs, r.get (dst.copy a b) = r.get a)
    (copy : ∀ v a b, dst.copy (r.set v a) b = r.set v b) :
    ActionRequires R (do let a ← readReg r; let b ← readReg r; writeReg r (g a b) :
      SailM PUnit) := by
  unfold ActionRequires
  intro V _ s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  show Agree V (r.set (g (r.get s.regs) (r.get s.regs)) s.regs)
    (r.set (g (r.get t.regs) (r.get t.regs)) t.regs)
  intro l hl
  cases he : overlap dst l with
  | true =>
    obtain rfl := unique l he
    have hv : r.get s.regs = r.get t.regs :=
      (hget s.regs t.regs).symm.trans (congrArg r.get (ha _ hl))
    rw [hv]
    have e1 := copy (g (r.get t.regs) (r.get t.regs)) s.regs s.regs
    have e2 := copy (g (r.get t.regs) (r.get t.regs)) s.regs t.regs
    rw [← e1, ← e2, copy_src, copy_dst]
  | false =>
    have ha' := Loc.copy_frame dst l he (r.set (g (r.get s.regs) (r.get s.regs)) s.regs) s.regs l
      (by simp)
    have hb' := Loc.copy_frame dst l he (r.set (g (r.get t.regs) (r.get t.regs)) t.regs) t.regs l
      (by simp)
    rw [copy] at ha' hb'
    exact agreeAt_trans (agreeAt_trans (agreeAt_symm ha') (ha l hl)) hb'

section Pmu
omit [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]

/-- **Per run**: under `Debug.Off`, `Debug.UserCtx` and no `FEAT_PMUv3_ICNTR`, a successful
`PMUEvent ev` keeps `choiceState` and `choiceOcc`, for every event (overflow paths included: the
instruction counter, the only drawing callee, is not reached). No register agreement is assumed. -/
theorem pmuEvent_keeps_choice (ev : BitVec 16) {s t : State} (hoff : Debug.Off s)
    (hu : Debug.UserCtx s) (hic : featureAt s.regs .FEAT_PMUv3_ICNTR = false)
    (h : (PMUEvent ev : SailM Unit) s = .ok () t) :
    t.choiceState = s.choiceState ∧ t.choiceOcc = s.choiceOcc := by
  have e : Int.toNatChecked (num_of_Feature .FEAT_PMUv3_ICNTR) = 202 := by decide
  have hic' : s.regs.FeatureImpl[202] = false := by
    simp only [featureAt, e] at hic
    simpa using hic
  obtain ⟨_, t', h', hq⟩ := Debug.Off.pmu_quietOcc s hoff hu hic' ev
  obtain ⟨t'', h'', -, -, -, hcs, -⟩ := Debug.Off.pmu_quiet s hoff hu ev
  rw [h] at h' h''
  cases h'; cases h''
  exact ⟨hcs, hq.2.1⟩

/-- **Pair** (corollary): two runs with equal `choiceState` and `choiceOcc` before end with equal
ones, with no agreement on any register. -/
theorem pmuEvent_choice_agreeOff (ev : BitVec 16) {s₁ s₂ t₁ t₂ : State}
    (hoff₁ : Debug.Off s₁) (hoff₂ : Debug.Off s₂) (hu₁ : Debug.UserCtx s₁)
    (hu₂ : Debug.UserCtx s₂) (hic₁ : featureAt s₁.regs .FEAT_PMUv3_ICNTR = false)
    (hic₂ : featureAt s₂.regs .FEAT_PMUv3_ICNTR = false)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : (PMUEvent ev : SailM Unit) s₁ = .ok () t₁)
    (h₂ : (PMUEvent ev : SailM Unit) s₂ = .ok () t₂) :
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  obtain ⟨c₁, o₁⟩ := pmuEvent_keeps_choice ev hoff₁ hu₁ hic₁ h₁
  obtain ⟨c₂, o₂⟩ := pmuEvent_keeps_choice ev hoff₂ hu₂ hic₂ h₂
  exact ⟨c₁.trans (hcs.trans c₂.symm), o₁.trans (hocc.trans o₂.symm)⟩

end Pmu

end IsaWitness.ModelIface.Step.ChoiceAgreeOff
