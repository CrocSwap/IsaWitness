/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleChoice
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Arch.Export.PmuOcc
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
