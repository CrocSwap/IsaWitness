/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesTail
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Tail

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The post-entry PSTATE updates finish and reach the vector branch. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

omit hMF in
def postControl (s : State) := (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.FeatureImpl)

omit hMF in
abbrev PostRun (action : SailM Unit) (s : State) : Prop :=
  ∃ t, action s = .ok () t ∧ postControl t = postControl s

theorem postBind {first second : SailM Unit} {s : State}
    (hFirst : PostRun first s) (hNext : ∀ t, postControl t = postControl s → PostRun second t) :
    PostRun (first >>= fun _ => second) s := by
  obtain ⟨t, hr, ht⟩ := hFirst
  obtain ⟨u, hu, hf⟩ := hNext t ht
  exact ⟨u, by simp only [bind, EStateM.bind, hr, hu], hf.trans ht⟩

omit hMF in
def withPstate (s : State) (p : ProcState) : State :=
  { s with regs := Register.PSTATE.set p s.regs }

omit hMF in
def pupdate (change : ProcState → ProcState) : SailM Unit := do
  let p ← readReg Register.PSTATE
  writeReg Register.PSTATE (change p)

omit hMF in
def whenFeature (f : Feature) (action : SailM Unit) : SailM Unit := do
  if ← IsFeatureImplemented f then action else pure ()

theorem whenFeature_ok (f : Feature) (action : SailM Unit) (s : State)
    (h : featureAt s.regs f = true → PostRun action s) : PostRun (whenFeature f action) s := by
  cases on : featureAt s.regs f
  · exact ⟨s, by simp [whenFeature, feature_run, on, bind, EStateM.bind, pure_apply], rfl⟩
  · obtain ⟨t, ht, hc⟩ := h on
    exact ⟨t, by simp [whenFeature, feature_run, on, bind, EStateM.bind, ht], hc⟩

theorem pupdate_ok (f : ProcState → ProcState) (s : State)
    (hEl : (f s.regs.PSTATE).EL = s.regs.PSTATE.EL) (hRW : (f s.regs.PSTATE).nRW =
        s.regs.PSTATE.nRW) :
    PostRun (pupdate f) s := by
  let t := { s with regs := Register.PSTATE.set (f s.regs.PSTATE) s.regs }
  exact ⟨t, rfl, by simp only [postControl, t, Register.PSTATE_set, hEl, hRW]⟩

omit hMF in
def setNextBtype : SailM Unit := do
  writeReg Register.BTypeNext 0#2

omit hMF in
def ssbsTail : SailM Unit := do
  let p ← readReg Register.PSTATE
  let ctl ← SCTLR_read__1 ()
  writeReg Register.PSTATE { p with SSBS := _get_SCTLRType_DSSBS ctl }

theorem ssbsTail_ok (s : State) (hne : s.regs.PSTATE.EL ≠ EL0) :
    PostRun ssbsTail s := by
  have hCtl : SCTLR_read__1 () s = .ok (entrySctlr s.regs.PSTATE.EL s.regs) (bumpState 667 s) := by
    rw [sctlr_current_entry_eq _ _ rfl hne, sctlr_entry_run _ _ hne]
  let p := { s.regs.PSTATE with SSBS := _get_SCTLRType_DSSBS (entrySctlr s.regs.PSTATE.EL s.regs) }
  refine ⟨withPstate (bumpState 667 s) p, ?_, rfl⟩
  simp only [ssbsTail, bind, EStateM.bind, show readReg Register.PSTATE s = .ok s.regs.PSTATE s from
      rfl, hCtl]
  rfl

theorem postTail_split : pstateTail = (do
    whenFeature .FEAT_UAO (pupdate (fun p => { p with UAO := 0#1 }))
    whenFeature .FEAT_BTI (do pupdate (fun p => { p with BTYPE := 0#2 }); setNextBtype)
    whenFeature .FEAT_SSBS ssbsTail
    whenFeature .FEAT_MTE (pupdate (fun p => { p with TCO := 1#1 }))) := by
  simp only [pstateTail, whenFeature, pupdate, ssbsTail, setNextBtype,
    HaveUAOExt, HaveBTIExt, HaveSSBSExt, HaveMTEExt, bind_assoc, ite_bind_eq, pure_bind]

theorem pstateTail_forward (s : State) (hne : s.regs.PSTATE.EL ≠ EL0) :
    ∃ t, pstateTail s = .ok () t ∧
      t.regs.PSTATE.EL = s.regs.PSTATE.EL ∧ t.regs.PSTATE.nRW = s.regs.PSTATE.nRW ∧
      t.regs.FeatureImpl = s.regs.FeatureImpl := by
  have h : PostRun pstateTail s := by
    rw [postTail_split]
    refine postBind (whenFeature_ok _ _ s (fun _ => pupdate_ok _ s rfl rfl)) fun u hu => ?_
    refine postBind (whenFeature_ok _ _ u (fun _ => ?_)) fun v hv => ?_
    · refine postBind (pupdate_ok _ u rfl rfl) fun t _ => ⟨_, rfl, rfl⟩
    · have hel : v.regs.PSTATE.EL = s.regs.PSTATE.EL := congrArg Prod.fst (hv.trans hu)
      refine postBind (whenFeature_ok _ _ v (fun _ => ssbsTail_ok v (hel ▸ hne))) fun w _ => ?_
      exact whenFeature_ok _ _ w (fun _ => pupdate_ok _ w rfl rfl)
  obtain ⟨t, ht, hc⟩ := h
  refine ⟨t, ht, ?_⟩
  simpa only [postControl, Prod.mk.injEq] using hc


theorem currentSctlr_ok (s : State) (hne : s.regs.PSTATE.EL ≠ EL0) :
    SCTLR_read__1 () s = .ok (entrySctlr s.regs.PSTATE.EL s.regs) (bumpState 667 s) := by
  rw [sctlr_current_entry_eq _ _ rfl hne, sctlr_entry_run _ _ hne]

theorem panCond_ok (s : State) (hne : s.regs.PSTATE.EL ≠ EL0) :
    ∃ b t, panCond s = .ok b t ∧ t.regs = s.regs := by
  let u := (elIsInHost0 s).2
  have hHost : ELIsInHost EL0 s = .ok (elIsInHost0 s).1 u := elIsInHost0_run s
  have hu : u.regs = s.regs := elIsInHost0_regs s
  have curU := currentSctlr_ok u (hu ▸ hne)
  have curS := currentSctlr_ok s hne
  have readP (t : State) : ArmFull.readReg Register.PSTATE t = .ok t.regs.PSTATE t := rfl
  by_cases hP : featureAt s.regs .FEAT_PAN = true
  · by_cases h1 : s.regs.PSTATE.EL = EL1
    · refine ⟨_get_SCTLRType_SPAN (entrySctlr EL1 s.regs) == 0#1, bumpState 667 s, ?_, rfl⟩
      simp [panCond, HavePANExt, feature_run, hP, bind, EStateM.bind, pure_apply, readP, h1, curS]
    · by_cases h2 : s.regs.PSTATE.EL = EL2
      · have h21 : EL2 ≠ EL1 := by decide
        cases hHostOn : (elIsInHost0 s).1
        · refine ⟨false, u, ?_, hu⟩
          simp [panCond, HavePANExt, feature_run, hP, bind, EStateM.bind, pure_apply, readP,
            h21, h2, hHost, hHostOn]
        · refine ⟨_get_SCTLRType_SPAN (entrySctlr EL2 s.regs) == 0#1, bumpState 667 u, ?_, hu⟩
          simp [panCond, HavePANExt, feature_run, hP, bind, EStateM.bind, pure_apply, readP,
            h21, h2, hHost, hHostOn, curU, hu]
      · exact ⟨false, s, by simp [panCond, HavePANExt, feature_run, hP, bind, EStateM.bind,
          pure_apply, readP, h1, h2], rfl⟩
  · exact ⟨false, s, by simp [panCond, HavePANExt, feature_run, hP, bind, EStateM.bind, pure_apply],
      rfl⟩

theorem nmiCond_ok (el : BitVec 2) (s : State) (hne : el ≠ EL0)
    (no32 : noAArch32Above s.regs) :
    ∃ b t, nmiCond el s = .ok b t ∧ t.regs = s.regs := by
  have hMode : ELUsingAArch32 el s = .ok false (elUsing el s).2 := by
    rw [elUsing_run el s hne, elUsing_false el s no32 hne]
  cases hN : featureAt s.regs .FEAT_NMI <;>
    simp [nmiCond, HaveFeatNMI, feature_run, hN, bind, EStateM.bind, pure_apply, hMode,
        elUsing_regs]

theorem p5N_ok (b : Bool) (s : State) (hne : s.regs.PSTATE.EL ≠ EL0) :
    PostRun (p5N b) s := by
  cases b
  · exact ⟨s, rfl, rfl⟩
  · have hCtl := currentSctlr_ok s hne
    let p := { s.regs.PSTATE with ALLINT := ~~~(_get_SCTLRType_SPINTMASK (entrySctlr
                                    s.regs.PSTATE.EL s.regs)) }
    refine ⟨withPstate (bumpState 667 s) p, ?_, rfl⟩
    simp only [p5N, ite_true, PreSail.readReg_apply, bind, EStateM.bind, hCtl]
    rfl

theorem p5A_ok (s : State) : PostRun p5A s :=
  ⟨withPstate s {s.regs.PSTATE with SS := 0#1}, rfl, rfl⟩

theorem p5M_ok (s : State) : PostRun (p5M false) s := by
  have hs : p5M false = (do
      pupdate (fun p => {p with D := Sail.BitVec.extractLsb 0b1111#4 3 3})
      pupdate (fun p => {p with A := Sail.BitVec.extractLsb 0b1111#4 2 2})
      pupdate (fun p => {p with I := Sail.BitVec.extractLsb 0b1111#4 1 1})
      pupdate (fun p => {p with F := Sail.BitVec.extractLsb 0b1111#4 0 0})
      pupdate (fun p => {p with IL := 0#1})
      pure ()) := by
    simp only [p5M, pupdate, bind_assoc, Bool.false_eq_true, ite_false, bind_pure]
  rw [hs]
  repeat' (first
    | refine postBind (pupdate_ok _ _ rfl rfl) fun _ _ => ?_
    | exact pupdate_ok _ _ rfl rfl
    | exact ⟨_, rfl, rfl⟩)

theorem p5P_ok (b : Bool) (s : State) : PostRun (p5P b) s := by
  cases b
  · exact ⟨s, rfl, rfl⟩
  · exact ⟨withPstate s {s.regs.PSTATE with PAN := 1#1}, rfl, rfl⟩

theorem postCond {cond : SailM Bool} {next : Bool → SailM Unit} {s : State}
    (before : ∃ b t, cond s = .ok b t ∧ t.regs = s.regs)
    (after : ∀ b t, t.regs = s.regs → PostRun (next b) t) :
    PostRun (cond >>= next) s := by
  obtain ⟨b, t, ht, hr⟩ := before
  obtain ⟨u, hu, hf⟩ := after b t hr
  exact ⟨u, by simp only [bind, EStateM.bind, ht, hu], hf.trans (congrArg (fun r =>
      (r.PSTATE.EL, r.PSTATE.nRW, r.FeatureImpl)) hr)⟩

theorem postPstate_prefix_ok (el : BitVec 2) (s : State)
    (hne : el ≠ EL0) (hAt : s.regs.PSTATE.EL = el) (no32 : noAArch32Above s.regs) :
    PostRun (p5A >>= fun _ => nmiCond el >>= fun b => p5N b >>= fun _ =>
      p5M false >>= fun _ => panCond >>= fun c => p5P c >>= fun _ => pstateTail) s := by
  refine postBind (p5A_ok s) fun u hu => ?_
  have features : u.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.2.2) hu
  have hNo32 : noAArch32Above u.regs := by simpa [noAArch32Above, featureAt, features] using no32
  refine postCond (nmiCond_ok el u hne hNo32) fun n v same => ?_
  have hU : u.regs.PSTATE.EL = el := (congrArg Prod.fst hu).trans hAt
  have hV : v.regs.PSTATE.EL = el := by rw [same, hU]
  refine postBind (p5N_ok n v (hV ▸ hne)) fun w hw => ?_
  have hW : w.regs.PSTATE.EL = el := (congrArg Prod.fst hw).trans hV
  refine postBind (p5M_ok w) fun x hx => ?_
  have hX : x.regs.PSTATE.EL = el := (congrArg Prod.fst hx).trans hW
  refine postCond (panCond_ok x (hX ▸ hne)) fun pan y hrs => ?_
  have hY : y.regs.PSTATE.EL = el := by rw [hrs, hX]
  refine postBind (p5P_ok pan y) fun z hz => ?_
  have hZ : z.regs.PSTATE.EL = el := (congrArg Prod.fst hz).trans hY
  obtain ⟨t, ht, p, r, f⟩ := pstateTail_forward z (hZ ▸ hne)
  exact ⟨t, ht, by simp only [postControl, p, r, f]⟩


theorem post5_reaches_vector (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (sync : Bool) (vo : Int) (psr : BitVec 64) (s : State)
    (hne : el ≠ EL0) (hAt : s.regs.PSTATE.EL = el) (no32 : noAArch32Above s.regs) :
    ∃ t, post5 el rec ret off sync false vo psr s = vecTail vo t ∧
      t.regs.PSTATE.EL = el ∧ t.regs.PSTATE.nRW = s.regs.PSTATE.nRW ∧
      t.regs.FeatureImpl = s.regs.FeatureImpl := by
  obtain ⟨t, ht, hc⟩ := postPstate_prefix_ok el s hne hAt no32
  obtain ⟨hel, hRW, hFeat⟩ := by simpa only [postControl, Prod.mk.injEq] using hc
  refine ⟨t, ?_, hel.trans hAt, hRW, hFeat⟩
  let updates : SailM Unit := do
    p5A
    let nmi ← nmiCond el
    p5N nmi
    p5M false
    let pan ← panCond
    p5P pan
    pstateTail
  have hSplit : post5 el rec ret off sync false vo psr = (updates >>= fun _ => vecTail vo) := by
    simp only [updates, post5_split, p5R_split, bind_assoc]
  rw [hSplit]
  change updates s = .ok () t at ht
  simp only [bind, EStateM.bind, ht]

end IsaWitness.Std.Exception
end

