/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.RunOk
public import IsaWitness.Forms.TwoRun.BranchGcs
public import IsaWitness.Forms.Branch.Data
public import IsaWitness.Forms.TwoRun.Ready
public import IsaWitness.Forms.TwoRun.ReadyState

/-!
# `Forms.TwoRun.Witness`: a concrete state satisfying the branch rules' precondition (D1634)

`wState`: the inventory's ready state (`BtiStep.readyState false`: EL0, AArch64, every
non-AArch32 feature implemented except BTI) with SPE, BRBE and GCS cleared. It is `UserReady`
for every form whose decode latch admits the initial `SEE` (`wState_ready`) and satisfies
`GcsInv` (`wState_gcsInv`). With `run_ok` this gives the step non-vacuity witness in Release.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false
open IsaWitness.Forms.Impl
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)

/-- Feature-vector indices cleared in the witness. -/
@[expose] noncomputable def offIdx : List Nat :=
  [Sail.Int.toNatChecked (num_of_Feature .FEAT_SPE),
    Sail.Int.toNatChecked (num_of_Feature .FEAT_BRBE),
    Sail.Int.toNatChecked (num_of_Feature .FEAT_GCS)]

/-- The ready feature vector with SPE, BRBE and GCS cleared. -/
@[expose] noncomputable def wFeat : Vector Bool 259 :=
  Vector.ofFn fun i => if i.val ∈ offIdx then false else (Impl.BtiStep.featVec false)[i]

/-- The witness state. -/
@[expose] noncomputable def wState : State :=
  { Impl.BtiStep.readyState false with
    regs := { (Impl.BtiStep.readyState false).regs with FeatureImpl := wFeat } }

theorem wState_feat (F : Feature) (h : Sail.Int.toNatChecked (num_of_Feature F) ∉ offIdx) :
    featureAt wState.regs F = featureAt (Impl.BtiStep.readyState false).regs F := by
  show wFeat[Sail.Int.toNatChecked (num_of_Feature F)]! =
    (Impl.BtiStep.featVec false)[Sail.Int.toNatChecked (num_of_Feature F)]!
  by_cases hn : Sail.Int.toNatChecked (num_of_Feature F) < 259
  · rw [getElem!_pos wFeat _ hn, getElem!_pos (Impl.BtiStep.featVec false) _ hn]
    simp only [wFeat, Vector.getElem_ofFn, h, ite_false]
    rfl
  · rw [getElem!_neg wFeat _ hn, getElem!_neg (Impl.BtiStep.featVec false) _ hn]

theorem wState_off (F : Feature) (h : Sail.Int.toNatChecked (num_of_Feature F) ∈ offIdx) :
    featureAt wState.regs F = false := by
  show wFeat[Sail.Int.toNatChecked (num_of_Feature F)]! = false
  have hn : Sail.Int.toNatChecked (num_of_Feature F) < 259 := by
    simp only [offIdx, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> rw [h] <;> decide
  rw [getElem!_pos wFeat _ hn]
  simp only [wFeat, Vector.getElem_ofFn, h, ite_true]

set_option maxRecDepth 8192 in
theorem wState_gcsInv : GcsInv wState.regs :=
  ⟨⟨rfl, wState_off _ (by decide), wState_off _ (by decide)⟩, wState_off _ (by decide)⟩

/-- The attribute condition survives a change of the features in `offIdx`. Stated for two abstract
register maps, so that no register map is unfolded. -/
theorem mair_feat {r r' : Regs}
    (hf : ∀ F : Feature, Sail.Int.toNatChecked (num_of_Feature F) ∉ offIdx →
      featureAt r' F = featureAt r F)
    (scr3 : Register.SCR_EL3.get r' = Register.SCR_EL3.get r)
    (hcr : Register.HCR_EL2.get r' = Register.HCR_EL2.get r)
    (scr : Register.SCR.get r' = Register.SCR.get r)
    (mair1 : Register.MAIR_EL1.get r' = Register.MAIR_EL1.get r)
    (mair2 : Register.MAIR_EL2.get r' = Register.MAIR_EL2.get r)
    (h : MairEncodingsWellFormed r) : MairEncodingsWellFormed r' := by
  have host : Leak.WalkRegime.host0R r' = Leak.WalkRegime.host0R r := by
    -- One definition at a time: unfolding all of them at once is too large.
    have e1 : Regime.haveEL r' = Regime.haveEL r := by
      funext el; simp (disch := decide) only [Regime.haveEL, hf]
    have e2 : Regime.haveAArch64 r' = Regime.haveAArch64 r := by
      simp (disch := decide) only [Regime.haveAArch64, hf]
    have e3 : Regime.haveAArch32EL r' = Regime.haveAArch32EL r := by
      funext el; simp (disch := decide) only [Regime.haveAArch32EL, hf]
    have e4 : Regime.scrGen r' = Regime.scrGen r := by simp only [Regime.scrGen, e2, scr3, scr]
    have sel2 := hf .FEAT_SEL2 (by decide)
    have vhe := hf .FEAT_VHE (by decide)
    have e5 : Leak.WalkRegime.secBelowR r' = Leak.WalkRegime.secBelowR r := by
      unfold Leak.WalkRegime.secBelowR; rw [e1, e2, e4, sel2]
    have e6 (el : BitVec 2) : Leak.WalkRegime.elUsingR el r' = Leak.WalkRegime.elUsingR el r := by
      unfold Leak.WalkRegime.elUsingR; rw [e1, e2, e3, e5, scr3, hcr, sel2, vhe]
    have e7 : Leak.WalkRegime.el2EnabledR r' = Leak.WalkRegime.el2EnabledR r := by
      unfold Leak.WalkRegime.el2EnabledR; rw [e1, e4, e6, scr3, sel2]
    unfold Leak.WalkRegime.host0R
    rw [e6, e7, hcr, vhe]
  simp (disch := decide) only [MairEncodingsWellFormed, MairByteOk, host, mair1, mair2, hf]
  exact h

/-- Readiness survives replacing the feature vector by one that agrees off `offIdx` and has
FEAT_BRBE cleared (stated for an abstract state, so no concrete register map is evaluated). -/
theorem ready_feat (f : Form) (s0 : State) (v : Vector Bool 259) (h : UserReady f s0)
    (hf : ∀ F : Feature, Sail.Int.toNatChecked (num_of_Feature F) ∉ offIdx →
      featureAt { s0.regs with FeatureImpl := v } F = featureAt s0.regs F)
    (hbrbe : featureAt { s0.regs with FeatureImpl := v } .FEAT_BRBE = false) :
    UserReady f { s0 with regs := { s0.regs with FeatureImpl := v } } := by
  obtain ⟨el0, aarch64, aa64, seeLt, seeGe, noA32, impl, sec, census⟩ := h
  obtain ⟨dbg, pmu, pa, zb, brbe, rme, enc⟩ := census
  obtain ⟨res0, mair, gpt, realm⟩ := enc
  have aa64' : featureAt { s0.regs with FeatureImpl := v } .FEAT_AA64EL0 = true := by
    rw [hf _ (by decide)]; exact aa64
  have noA32' := noA32
  rw [← hf _ (by decide), ← hf _ (by decide), ← hf _ (by decide)] at noA32'
  have impl' : ImplementationParametersWellFormed { s0.regs with FeatureImpl := v } := by
    simp (disch := decide) only [ImplementationParametersWellFormed,
      maximumNonStreamingVectorLength, hf]
    exact impl
  have sec' : SecurityEncodingValid { s0.regs with FeatureImpl := v } := by
    unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 at *
    rw [hf _ (by decide), hf _ (by decide), hf _ (by decide), hf _ (by decide)]
    exact sec
  have dbg' : DebugResourcesWellFormed { s0.regs with FeatureImpl := v } := by
    simp (disch := decide) only [DebugResourcesWellFormed, debugCountLimit, hf]
    exact dbg
  have zb' : ZeroBlockWellFormed { s0.regs with FeatureImpl := v } := by
    simp (disch := decide) only [ZeroBlockWellFormed, hf]
    exact zb
  have rme' : RmeDependencies { s0.regs with FeatureImpl := v } := by
    simp (disch := decide) only [RmeDependencies, hf]
    exact rme
  have res0' : Res0WalkWellFormed { s0.regs with FeatureImpl := v } := by
    simp (disch := decide) only [Res0WalkWellFormed, hf]
    exact res0
  have mair' : MairEncodingsWellFormed { s0.regs with FeatureImpl := v } :=
    mair_feat hf rfl rfl rfl rfl rfl mair
  have gpt' : GptConfigWellFormed { s0.regs with FeatureImpl := v } := by
    simp (disch := decide) only [GptConfigWellFormed, hf]
    exact gpt
  have realm' : RealmEL2 { s0.regs with FeatureImpl := v } := by
    simp (disch := decide) only [RealmEL2, hf]
    exact realm
  exact { el0 := el0, aarch64 := aarch64, aa64el0 := aa64', seeLt := seeLt, seeGe := seeGe,
            noAArch32Above := noA32', implementationParameters := impl',
            securityEncoding := sec',
            census := ⟨dbg', pmu, pa, zb', (fun hb => by rw [hbrbe] at hb; cases hb),
              rme', ⟨res0', mair', gpt', realm'⟩⟩ }

set_option maxRecDepth 8192 in
theorem wState_ready (f : Form) (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none) :
    UserReady f wState :=
  ready_feat f _ wFeat (ReadyState.readyState_ready f hidx hfl false) wState_feat
    (wState_off _ (by decide))

section quietOk
variable {I : Regs → Prop} (hI : ∀ r, I r → GcsInv r)
include hI

theorem quietOk_branchProg (target : BitVec 64) (kind : Model.BranchType) (conditional : Bool) :
    QuietOk I (Forms.Branch.branchProg target kind conditional) :=
  .setRegs (.skip (.peek fun _ =>
    .testF (fun s h => by simp [(hI _ h).1.2.2])
      (.testF (fun s h => by simp [(hI _ h).1.2.1]) (.setRegs .done))))

theorem quietOk_B (x : BitVec 26) : QuietOk I (Forms.Branch.B.exec.prog x) :=
  .peek fun _ => quietOk_branchProg hI _ _ _

theorem quietOk_notTaken : QuietOk I Forms.Branch.Cond.notTaken :=
  .testF (fun s h => by simp [(hI _ h).1.2.1]) .done

theorem quietOk_BCond (x : Forms.Branch.BCond.Fields) :
    QuietOk I (Forms.Branch.BCond.exec.prog x) :=
  .bump (.test (.peek fun _ => quietOk_branchProg hI _ _ _) (quietOk_notTaken hI))

theorem quietOk_Compare (z : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) :
    QuietOk I (Forms.Branch.Compare.program z sf rt imm) :=
  .test (.peek fun _ => quietOk_branchProg hI _ _ _) (quietOk_notTaken hI)

theorem quietOk_BitTest (v b5 : BitVec 1) (b40 rt : BitVec 5) (imm : BitVec 14) :
    QuietOk I (Forms.Branch.BitTest.program v b5 b40 rt imm) :=
  .test (.peek fun _ => quietOk_branchProg hI _ _ _) (quietOk_notTaken hI)

theorem quietOk_BL (x : BitVec 26) : QuietOk I (Forms.Branch.BL.exec.prog x) :=
  .skip (.testF (fun _ h => gcsPushAt_off (hI _ h).2)
    (.peek fun _ => .setRegs (.peek fun _ => quietOk_branchProg hI _ _ _)))

theorem quietOk_RET (x : Forms.Branch.RET.Fields) : QuietOk I (Forms.Branch.RET.exec.prog x) :=
  .bump (.peek fun _ => .skip (.testF (fun _ h => gcsPushAt_off (hI _ h).2)
    (.setRegs (quietOk_branchProg hI _ _ _))))

omit hI in
theorem quietOk_addSubImm (S op : Bool) (x : Forms.AddSubImm.Fields) :
    QuietOk I (Forms.AddSubImm.execProg S op x) :=
  .bump (.bump (.bump (.setRegs .done)))

omit hI in
theorem quietOk_bumps (ks : List Nat) {p : Prog} (hp : QuietOk I p) :
    QuietOk I (Impl.BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons k ks ih => exact .bump ih

theorem quietOk_btiCases {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (hE : ∀ x, QuietOk I (E.prog x)) :
    ∀ c ∈ Impl.BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] (x : F),
      QuietOk I (c.prog real x) := by
  intro c hc real _ x
  simp only [Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .setRegs (quietOk_bumps _ (hE x))
  · exact .setRegs (quietOk_bumps _ (.testF (fun s h => brInv_noBti (hI _ h).1 s rfl) (hE x)))
end quietOk

/-- A form whose case programs are `QuietOk` under `GcsInv` decodes to `.ok` from every ready
state satisfying `GcsInv`. -/
theorem quietOkForm_ok [Facts] (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = false) (hstep : d.Step)
    (hwb : ∀ w ∈ d.writes,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false)
    (hq : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
      QuietOk GcsInv (c.prog real x))
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) (s : State)
    (hu : UserReady f s) (hg : GcsInv s.regs) :
    ∃ t, (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t := by
  obtain ⟨c, hc, hh⟩ := Export.covers f d hd s hu
  have hst : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields) (pc : Int)
      (s : State), UserReady f s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    simpa only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] using hstep
  rw [hst c hc real x pc s hu hh]
  exact run_ok (fun _ _ fr hsub _ h => gcsInv_frames fr (fun w hm => (hwb w (hsub w hm)).1)
      (fun w hm => (hwb w (hsub w hm)).2) h)
    (hq c hc real x) (Export.framesOk f d hd c hc real x) (Export.writes_ok f d hd c hc real x)
    s hg

end IsaWitness.Forms.TwoRun
