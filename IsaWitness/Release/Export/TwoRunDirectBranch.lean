/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.TwoRun
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.Release.Export.FormsStepBranchDirect
import IsaWitness.Release.Export.FormsStepBranchGcs
import IsaWitness.Release.Export.SveV1.Step

/-! Direct branches under a public read policy, BTYPE zero and no SPE or BRBE.
BL additionally disables GCS. The synthetic inputs differ in their cycle count. -/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun
open IsaWitness.Release.FormsStep.BranchDirect IsaWitness.Release.FormsStep.BranchGcs
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace IsaWitness.Release.Export.TwoRunDirectBranch

private theorem ready (f : Form) (hi : -1 < f.seeIndex) (hf : f.seeFloor = none) :
    ∃ s : State, UserReady f s ∧ BrInv s.regs ∧ featureAt s.regs .FEAT_GCS = false := by
  let u := IsaWitness.Std.BtiStep.readyState false
  let a := (Vector.replicate 259 false).set
    (Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL0)) true (by decide)
  let b := a.set (Sail.Int.toNatChecked (num_of_Feature .FEAT_XS)) true (by decide)
  let c := b.set (Sail.Int.toNatChecked (num_of_Feature .FEAT_MTE2)) true (by decide)
  let s := { u with regs := { u.regs with FeatureImpl := c } }
  obtain ⟨el, aa, _, lt, ge, _, _, _, _⟩ :=
    ReadyState.readyState_ready f hi hf false
  refine ⟨s, ⟨el, aa, ?_, lt, ge, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · unfold ImplementationParametersWellFormed ValidImplementedVectorLength
    decide +kernel
  · unfold SecurityEncodingValid
    decide +kernel
  · have hx : featureAt s.regs .FEAT_XS = true := by decide +kernel
    have hm : featureAt s.regs .FEAT_MTE2 = true := by decide +kernel
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals simp only [DebugResourcesWellFormed, DebugCountOk, PmuCountersWellFormed,
      PAMaxWellFormed, ZeroBlockWellFormed, hx, hm, implies_true, and_self,
          BrbeRecordsWellFormed, RmeDependencies, Res0WalkWellFormed,
      MairEncodingsWellFormed, MairByteOk, GptConfigWellFormed, RealmEL2] <;> decide +kernel
  · unfold BrInv
    decide +kernel
  · decide +kernel

private theorem quietLink (x : BitVec 26) : Quiet
    (fun r => BrInv r ∧ featureAt r .FEAT_GCS = false) (Forms.Branch.BL.exec.prog x) :=
  .skip (.testF (fun _ h => gcsPushAt_off h.2)
    (.peek fun _ => .setRegs (.peek fun _ => quiet_branchProg (fun _ h => h.1) _ _ _)))

private theorem ordinaryInput {f : Form} (d : FormData f) (a : d.Fields)
    (hi : -1 < f.seeIndex) (hf : f.seeFloor = none)
    (hv : ∀ l ∈ d.reads, isVlow l = false) :
    ∃ (_ : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (_ : d.Fields) (_ : Int) (s s' : State) (real : Type),
    Exists fun [SailReal real] => Loc.field .FeatureImpl ∈ pub ∧
    (∀ l ∈ pub, isVlow l = false) ∧ (∀ l ∈ d.reads, l ∈ pub) ∧
    UserReady f s ∧ UserReady f s' ∧ Low ⟨pub, mem, BrInv⟩ s s' := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, h, hb, _⟩ := ready f hi hf
  refine ⟨id, Loc.field .FeatureImpl :: d.reads, fun _ => True, a, 0,
    s, { s with cycleCount := s.cycleCount + 1 }, R, inst, List.mem_cons_self, ?_,
    fun _ hl => List.mem_cons_of_mem _ hl, h, ?_, ?_, rfl, rfl, fun _ _ => rfl, hb, hb⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | h
    · rfl
    · exact hv _ h
  · exact ⟨h.el0, h.aarch64, h.aa64el0, h.seeLt, h.seeGe, h.noAArch32Above,
      h.implementationParameters, h.securityEncoding, h.census⟩
  · exact fun l _ => (inferInstance : ModelFacts.Model.LocFrame.Alg.Facts).agree_of_frames
      (fp := []) (g := id) (fun _ => rfl) (fun _ h => nomatch h) s.regs l
          (List.mem_singleton_self l)

private theorem ordinaryPair {f : Form} (d : FormData f)
    (hd : IsaWitness.Forms.Export.data f = some d)
    (hl : d.lawful = false) (step : d.Step)
    (e : IsaWitness.Forms.Impl.BtiStep.ExecSpec d.Fields)
    (hc : d.cases = IsaWitness.Forms.Impl.BtiStep.cases e f.seeIndex [])
    (hq : ∀ x, Quiet BrInv (e.prog x))
    (hw : ∀ w ∈ d.writes, isVlow w = false)
    (hb : ∀ w ∈ d.writes, w.overlaps (.pstate .BTYPE) = false ∧
      w.overlaps (.field .FeatureImpl) = false)
    {er : Event → Event} {pub : List Loc} {mem : Nat → Prop}
    (x : d.Fields) (pc : Int) {s s' : State} {real : Type} [SailReal real]
    (hf : Loc.field .FeatureImpl ∈ pub) (hv : ∀ l ∈ pub, isVlow l = false)
    (hr : ∀ l ∈ d.reads, l ∈ pub)
    (hu : UserReady f s) (hu' : UserReady f s') (hs : Low ⟨pub, mem, BrInv⟩ s s') :
    PairAt er ⟨pub, mem, BrInv⟩ ⟨pub, mem, BrInv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  refine quietForm_decode_pair (L := ⟨pub, mem, BrInv⟩) f d hd hl step hr
    (closed_of_noVlow hv hw) ?_ ?_ ?_ real x pc hu hu' hs
  · intro g fp fr hsub r h
    exact brInv_frames fr (fun w hm => (hb w (hsub w hm)).1)
      (fun w hm => (hb w (hsub w hm)).2) h
  · rw [hc]
    exact quiet_btiCases (fun _ h => h) e f.seeIndex [] hq
  · rw [hc]
    exact btiCases_ctx e f.seeIndex [] hf

theorem b_example : ∃ (_ : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (_ : Forms.Branch.B.data.Fields) (_ : Int) (s s' : State) (real : Type),
    Exists fun [SailReal real] => Loc.field .FeatureImpl ∈ pub ∧
    (∀ l ∈ pub, isVlow l = false) ∧ (∀ l ∈ Forms.Branch.B.data.reads, l ∈ pub) ∧
    UserReady Forms.Branch.B.form s ∧ UserReady Forms.Branch.B.form s' ∧
    Low ⟨pub, mem, BrInv⟩ s s' :=
  ordinaryInput Forms.Branch.B.data 2#26 (by decide) rfl (by decide)

theorem b_decode_pair (er : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (x : Forms.Branch.B.data.Fields) (pc : Int) (s s' : State) {real : Type} [SailReal real]
    (hf : Loc.field .FeatureImpl ∈ pub) (hv : ∀ l ∈ pub, isVlow l = false)
    (hr : ∀ l ∈ Forms.Branch.B.data.reads, l ∈ pub)
    (hu : UserReady Forms.Branch.B.form s) (hu' : UserReady Forms.Branch.B.form s')
    (hs : Low ⟨pub, mem, BrInv⟩ s s') :
    PairAt er ⟨pub, mem, BrInv⟩
      ⟨pub, mem, BrInv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x)) s s' :=
  ordinaryPair Forms.Branch.B.data rfl rfl step_b_data Forms.Branch.B.exec rfl
    (quiet_B (fun _ h => h))
    (by decide) (by decide) x pc hf hv hr hu hu' hs

theorem bl_example : ∃ (_ : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (_ : Forms.Branch.BL.data.Fields) (_ : Int) (s s' : State) (real : Type),
    Exists fun [SailReal real] => Loc.field .FeatureImpl ∈ pub ∧
    (∀ l ∈ pub, isVlow l = false) ∧ (∀ l ∈ Forms.Branch.BL.data.reads, l ∈ pub) ∧
    UserReady Forms.Branch.BL.form s ∧ UserReady Forms.Branch.BL.form s' ∧
    Low ⟨pub, mem, (fun r => BrInv r ∧ featureAt r .FEAT_GCS = false)⟩ s s' := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, h, hb, hg⟩ := ready Forms.Branch.BL.form (by decide) rfl
  refine ⟨id, Loc.field .FeatureImpl :: Forms.Branch.BL.data.reads, fun _ => True, 2#26, 0,
    s, { s with cycleCount := s.cycleCount + 1 }, R, inst, by decide, by decide,
    fun _ hl => List.mem_cons_of_mem _ hl, h, ?_, ?_, rfl, rfl, fun _ _ => rfl, ⟨hb, hg⟩, ⟨hb, hg⟩⟩
  · exact ⟨h.el0, h.aarch64, h.aa64el0, h.seeLt, h.seeGe, h.noAArch32Above,
      h.implementationParameters, h.securityEncoding, h.census⟩
  · exact fun l _ => (inferInstance : ModelFacts.Model.LocFrame.Alg.Facts).agree_of_frames
      (fp := []) (g := id) (fun _ => rfl) (fun _ h => nomatch h) s.regs l
          (List.mem_singleton_self l)

theorem bl_decode_pair (er : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (x : Forms.Branch.BL.data.Fields) (pc : Int) (s s' : State) {real : Type} [SailReal real]
    (hf : Loc.field .FeatureImpl ∈ pub) (hv : ∀ l ∈ pub, isVlow l = false)
    (hr : ∀ l ∈ Forms.Branch.BL.data.reads, l ∈ pub)
    (hu : UserReady Forms.Branch.BL.form s) (hu' : UserReady Forms.Branch.BL.form s')
    (hs : Low ⟨pub, mem, (fun r => BrInv r ∧ featureAt r .FEAT_GCS = false)⟩ s s') :
    PairAt er ⟨pub, mem, (fun r => BrInv r ∧ featureAt r .FEAT_GCS = false)⟩
      ⟨pub, mem, (fun r => BrInv r ∧ featureAt r .FEAT_GCS = false)⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x)) s s' := by
  have hw : ∀ w ∈ Forms.Branch.BL.data.writes, isVlow w = false := by decide
  have hb : ∀ w ∈ Forms.Branch.BL.data.writes,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false := by decide
  refine quietForm_decode_pair
    (L := ⟨pub, mem, (fun r => BrInv r ∧ featureAt r .FEAT_GCS = false)⟩)
    Forms.Branch.BL.form Forms.Branch.BL.data rfl rfl
    step_bl_form hr (closed_of_noVlow hv hw) ?_
    (quiet_btiCases (fun _ h => h.1) Forms.Branch.BL.exec
        Forms.Branch.BL.form.seeIndex [] (quietLink))
    (btiCases_ctx Forms.Branch.BL.exec Forms.Branch.BL.form.seeIndex [] hf) real x pc hu hu' hs
  intro g fp fr hsub r h
  have he : ∀ w ∈ fp, w.overlaps (.field .FeatureImpl) = false :=
    fun w hm => (hb w (hsub w hm)).2
  refine ⟨brInv_frames fr (fun w hm => (hb w (hsub w hm)).1) he h.1, ?_⟩
  have eq := (inferInstance : ModelFacts.Model.LocFrame.Alg.Facts).agree_of_frames fr he r
  exact (IsaWitness.Std.FeatureGate.feature_agree .FEAT_GCS eq
      (List.mem_singleton_self _)).symm.trans h.2

theorem bcond_example : ∃ (_ : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (_ : Forms.Branch.BCond.data.Fields) (_ : Int) (s s' : State) (real : Type),
    Exists fun [SailReal real] => Loc.field .FeatureImpl ∈ pub ∧
    (∀ l ∈ pub, isVlow l = false) ∧ (∀ l ∈ Forms.Branch.BCond.data.reads, l ∈ pub) ∧
    UserReady Forms.Branch.BCond.form s ∧ UserReady Forms.Branch.BCond.form s' ∧
    Low ⟨pub, mem, BrInv⟩ s s' :=
  ordinaryInput Forms.Branch.BCond.data ⟨2, 1⟩ (by decide) rfl (by decide)

theorem bcond_decode_pair (er : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (x : Forms.Branch.BCond.data.Fields) (pc : Int) (s s' : State) {real : Type} [SailReal real]
    (hf : Loc.field .FeatureImpl ∈ pub) (hv : ∀ l ∈ pub, isVlow l = false)
    (hr : ∀ l ∈ Forms.Branch.BCond.data.reads, l ∈ pub)
    (hu : UserReady Forms.Branch.BCond.form s) (hu' : UserReady Forms.Branch.BCond.form s')
    (hs : Low ⟨pub, mem, BrInv⟩ s s') :
    PairAt er ⟨pub, mem, BrInv⟩
      ⟨pub, mem, BrInv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Branch.BCond.data.encode x)) s s' :=
  ordinaryPair Forms.Branch.BCond.data rfl rfl step_bcond_data Forms.Branch.BCond.exec rfl
    (quiet_BCond (fun _ h => h))
    (by decide) (by decide) x pc hf hv hr hu hu' hs

theorem cbz_example : ∃ (_ : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (_ : Forms.Branch.CBZ.data.Fields) (_ : Int) (s s' : State) (real : Type),
    Exists fun [SailReal real] => Loc.field .FeatureImpl ∈ pub ∧
    (∀ l ∈ pub, isVlow l = false) ∧ (∀ l ∈ Forms.Branch.CBZ.data.reads, l ∈ pub) ∧
    UserReady Forms.Branch.CBZ.form s ∧ UserReady Forms.Branch.CBZ.form s' ∧
    Low ⟨pub, mem, BrInv⟩ s s' :=
  ordinaryInput Forms.Branch.CBZ.data ⟨1, 2, 7⟩ (by decide) rfl (by decide)

theorem cbz_decode_pair (er : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (x : Forms.Branch.CBZ.data.Fields) (pc : Int) (s s' : State) {real : Type} [SailReal real]
    (hf : Loc.field .FeatureImpl ∈ pub) (hv : ∀ l ∈ pub, isVlow l = false)
    (hr : ∀ l ∈ Forms.Branch.CBZ.data.reads, l ∈ pub)
    (hu : UserReady Forms.Branch.CBZ.form s) (hu' : UserReady Forms.Branch.CBZ.form s')
    (hs : Low ⟨pub, mem, BrInv⟩ s s') :
    PairAt er ⟨pub, mem, BrInv⟩
      ⟨pub, mem, BrInv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Branch.CBZ.data.encode x)) s s' :=
  ordinaryPair Forms.Branch.CBZ.data rfl rfl step_cbz_data Forms.Branch.CBZ.exec rfl
    (fun x => quiet_Compare (fun _ h => h) true x.sf x.Rt x.imm19)
    (by decide) (by decide) x pc hf hv hr hu hu' hs

theorem cbnz_example : ∃ (_ : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (_ : Forms.Branch.CBNZ.data.Fields) (_ : Int) (s s' : State) (real : Type),
    Exists fun [SailReal real] => Loc.field .FeatureImpl ∈ pub ∧
    (∀ l ∈ pub, isVlow l = false) ∧ (∀ l ∈ Forms.Branch.CBNZ.data.reads, l ∈ pub) ∧
    UserReady Forms.Branch.CBNZ.form s ∧ UserReady Forms.Branch.CBNZ.form s' ∧
    Low ⟨pub, mem, BrInv⟩ s s' :=
  ordinaryInput Forms.Branch.CBNZ.data ⟨1, 2, 7⟩ (by decide) rfl (by decide)

theorem cbnz_decode_pair (er : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (x : Forms.Branch.CBNZ.data.Fields) (pc : Int) (s s' : State) {real : Type} [SailReal real]
    (hf : Loc.field .FeatureImpl ∈ pub) (hv : ∀ l ∈ pub, isVlow l = false)
    (hr : ∀ l ∈ Forms.Branch.CBNZ.data.reads, l ∈ pub)
    (hu : UserReady Forms.Branch.CBNZ.form s) (hu' : UserReady Forms.Branch.CBNZ.form s')
    (hs : Low ⟨pub, mem, BrInv⟩ s s') :
    PairAt er ⟨pub, mem, BrInv⟩
      ⟨pub, mem, BrInv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Branch.CBNZ.data.encode x)) s s' :=
  ordinaryPair Forms.Branch.CBNZ.data rfl rfl step_cbnz_data Forms.Branch.CBNZ.exec rfl
    (fun x => quiet_Compare (fun _ h => h) false x.sf x.Rt x.imm19)
    (by decide) (by decide) x pc hf hv hr hu hu' hs

theorem tbz_example : ∃ (_ : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (_ : Forms.Branch.TBZ.data.Fields) (_ : Int) (s s' : State) (real : Type),
    Exists fun [SailReal real] => Loc.field .FeatureImpl ∈ pub ∧
    (∀ l ∈ pub, isVlow l = false) ∧ (∀ l ∈ Forms.Branch.TBZ.data.reads, l ∈ pub) ∧
    UserReady Forms.Branch.TBZ.form s ∧ UserReady Forms.Branch.TBZ.form s' ∧
    Low ⟨pub, mem, BrInv⟩ s s' :=
  ordinaryInput Forms.Branch.TBZ.data ⟨1, 3, 2, 7⟩ (by decide) rfl (by decide)

theorem tbz_decode_pair (er : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (x : Forms.Branch.TBZ.data.Fields) (pc : Int) (s s' : State) {real : Type} [SailReal real]
    (hf : Loc.field .FeatureImpl ∈ pub) (hv : ∀ l ∈ pub, isVlow l = false)
    (hr : ∀ l ∈ Forms.Branch.TBZ.data.reads, l ∈ pub)
    (hu : UserReady Forms.Branch.TBZ.form s) (hu' : UserReady Forms.Branch.TBZ.form s')
    (hs : Low ⟨pub, mem, BrInv⟩ s s') :
    PairAt er ⟨pub, mem, BrInv⟩
      ⟨pub, mem, BrInv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Branch.TBZ.data.encode x)) s s' :=
  ordinaryPair Forms.Branch.TBZ.data rfl rfl step_tbz_data Forms.Branch.TBZ.exec rfl
    (fun x => quiet_BitTest (fun _ h => h) 0 x.b5 x.b40 x.Rt x.imm14)
    (by decide) (by decide) x pc hf hv hr hu hu' hs

theorem tbnz_example : ∃ (_ : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (_ : Forms.Branch.TBNZ.data.Fields) (_ : Int) (s s' : State) (real : Type),
    Exists fun [SailReal real] => Loc.field .FeatureImpl ∈ pub ∧
    (∀ l ∈ pub, isVlow l = false) ∧ (∀ l ∈ Forms.Branch.TBNZ.data.reads, l ∈ pub) ∧
    UserReady Forms.Branch.TBNZ.form s ∧ UserReady Forms.Branch.TBNZ.form s' ∧
    Low ⟨pub, mem, BrInv⟩ s s' :=
  ordinaryInput Forms.Branch.TBNZ.data ⟨1, 3, 2, 7⟩ (by decide) rfl (by decide)

theorem tbnz_decode_pair (er : Event → Event) (pub : List Loc) (mem : Nat → Prop)
    (x : Forms.Branch.TBNZ.data.Fields) (pc : Int) (s s' : State) {real : Type} [SailReal real]
    (hf : Loc.field .FeatureImpl ∈ pub) (hv : ∀ l ∈ pub, isVlow l = false)
    (hr : ∀ l ∈ Forms.Branch.TBNZ.data.reads, l ∈ pub)
    (hu : UserReady Forms.Branch.TBNZ.form s) (hu' : UserReady Forms.Branch.TBNZ.form s')
    (hs : Low ⟨pub, mem, BrInv⟩ s s') :
    PairAt er ⟨pub, mem, BrInv⟩
      ⟨pub, mem, BrInv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Forms.Branch.TBNZ.data.encode x)) s s' :=
  ordinaryPair Forms.Branch.TBNZ.data rfl rfl step_tbnz_data Forms.Branch.TBNZ.exec rfl
    (fun x => quiet_BitTest (fun _ h => h) 1 x.b5 x.b40 x.Rt x.imm14)
    (by decide) (by decide) x pc hf hv hr hu hu' hs

end IsaWitness.Release.Export.TwoRunDirectBranch
