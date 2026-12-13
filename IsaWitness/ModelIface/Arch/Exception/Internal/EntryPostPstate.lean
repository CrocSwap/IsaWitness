/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryFps
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Tail
import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesEarly
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Regime
open IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 250000

omit hMF in
private def erasePostRegs (r : Regs) : Regs :=
  let p := { r.PSTATE with
    SS := 0#1
    ALLINT := 0#1
    D := 0#1
    A := 0#1
    I := 0#1
    F := 0#1
    IL := 0#1
    PAN := 0#1
    UAO := 0#1
    BTYPE := 0#2
    SSBS := 0#1
    TCO := 0#1 }
  { r with PSTATE := p, BTypeNext := 0#2 }

omit hMF in
private abbrev pmask (s : State) := erasePostRegs s.regs

private theorem sctlrCurrent_regs : Preserves (fun s : State => s.regs) (SCTLR_read__1 ()) := by
  intro s
  by_cases he : s.regs.PSTATE.EL = EL0
  · have hr := s1Regime0_cases s
    have hn : (s1Regime0 s).1 ≠ EL0 := by rcases hr with h | h | h <;> rw [h] <;> decide

    simp only [SCTLR_read__1, S1TranslationRegime__1, Bind.bind, EStateM.bind,
      show readReg Register.PSTATE s = .ok s.regs.PSTATE s from rfl, he,
      s1Regime0_run, sctlr_entry_run _ _ hn, stateOf]
    exact IsaWitness.Std.Regime.s1Regime0_regs s
  · rw [sctlr_current_entry_eq _ s rfl he, sctlr_entry_run _ s he]
    rfl

omit hMF in
private noncomputable def updatePostPstate (f : ProcState → ProcState) : SailM Unit := do
  let p ← readReg Register.PSTATE
  writeReg Register.PSTATE (f p)

omit hMF in
private noncomputable def updatePostPstateWithSctlr (f : ProcState → BitVec 64 → ProcState) : SailM
    Unit := do
  let p ← readReg Register.PSTATE
  let ctl ← SCTLR_read__1 ()
  writeReg Register.PSTATE (f p ctl)

private theorem postPstate_update_frame (f : ProcState → ProcState)
    (keep : ∀ r : Regs, erasePostRegs { r with PSTATE := f r.PSTATE } = erasePostRegs r) :
    Preserves pmask (updatePostPstate f) := fun s => keep s.regs

private theorem postPstate_updateSctlr_frame (f : ProcState → BitVec 64 → ProcState)
    (keep : ∀ (r : Regs) (ctl : BitVec 64), erasePostRegs { r with PSTATE := f r.PSTATE ctl } =
        erasePostRegs r) :
    Preserves pmask (updatePostPstateWithSctlr f) := by
  intro s
  have hr := sctlrCurrent_regs s
  have hread : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  cases h : SCTLR_read__1 () s with
  | ok ctl t =>
      rw [h] at hr
      change t.regs = s.regs at hr
      simp only [updatePostPstateWithSctlr, Bind.bind, EStateM.bind, hread, h, stateOf]
      change erasePostRegs { t.regs with PSTATE := f s.regs.PSTATE ctl } = erasePostRegs s.regs
      rw [hr]
      exact keep s.regs ctl
  | error error t =>
      rw [h] at hr
      simp only [updatePostPstateWithSctlr, Bind.bind, EStateM.bind, hread, h, stateOf]
      exact congrArg erasePostRegs hr

private theorem p5N_mask (b : Bool) : Preserves pmask (p5N b) := by
  cases b
  · exact pure_preserves _ ()
  · exact postPstate_updateSctlr_frame
      (fun p ctl => { p with ALLINT := ~~~(_get_SCTLRType_SPINTMASK ctl) }) (fun _ _ => rfl)

private theorem p5A_mask : Preserves pmask p5A := fun _ => rfl

private theorem p5M_mask : Preserves pmask (p5M false) := by
  have keepD : Preserves pmask (updatePostPstate (fun p =>
      { p with D := Sail.BitVec.extractLsb 0b1111#4 3 3 })) :=
    postPstate_update_frame _ (fun _ => rfl)
  have keepA : Preserves pmask (updatePostPstate (fun p =>
      { p with A := Sail.BitVec.extractLsb 0b1111#4 2 2 })) :=
    postPstate_update_frame _ (fun _ => rfl)
  have keepI : Preserves pmask (updatePostPstate (fun p =>
      { p with I := Sail.BitVec.extractLsb 0b1111#4 1 1 })) :=
    postPstate_update_frame _ (fun _ => rfl)
  have keepF : Preserves pmask (updatePostPstate (fun p =>
      { p with F := Sail.BitVec.extractLsb 0b1111#4 0 0 })) :=
    postPstate_update_frame _ (fun _ => rfl)
  have keepIL : Preserves pmask (updatePostPstate (fun p => { p with IL := 0#1 })) :=
    postPstate_update_frame _ (fun _ => rfl)
  change Preserves pmask (do
    updatePostPstate (fun p => { p with D := Sail.BitVec.extractLsb 0b1111#4 3 3 })
    updatePostPstate (fun p => { p with A := Sail.BitVec.extractLsb 0b1111#4 2 2 })
    updatePostPstate (fun p => { p with I := Sail.BitVec.extractLsb 0b1111#4 1 1 })
    updatePostPstate (fun p => { p with F := Sail.BitVec.extractLsb 0b1111#4 0 0 })
    updatePostPstate (fun p => { p with IL := 0#1 })
    pure ())
  simp only [Bind.bind]
  repeat' first
    | with_reducible assumption
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | intro value
  rfl

private theorem p5P_mask (b : Bool) : Preserves pmask (p5P b) := by
  cases b <;> intro s <;> rfl

private theorem feature_mask (f : Feature) : Preserves pmask (IsFeatureImplemented f) :=
  fun _ => rfl

private theorem btypeNext_mask (v : BitVec 2) : Preserves pmask (writeReg Register.BTypeNext v) :=
  fun _ => rfl

private theorem pstateTail_mask : Preserves pmask pstateTail := by
  have uao : Preserves pmask (HaveUAOExt ()) := feature_mask .FEAT_UAO
  have bti : Preserves pmask (HaveBTIExt ()) := feature_mask .FEAT_BTI
  have ssbs : Preserves pmask (HaveSSBSExt ()) := feature_mask .FEAT_SSBS
  have mte : Preserves pmask (HaveMTEExt ()) := feature_mask .FEAT_MTE
  have wuao : Preserves pmask (updatePostPstate (fun p => { p with UAO := 0#1 })) :=
    postPstate_update_frame _ (fun _ => rfl)
  have wbti : Preserves pmask (updatePostPstate (fun p => { p with BTYPE := 0#2 })) :=
    postPstate_update_frame _ (fun _ => rfl)
  have wssbs : Preserves pmask (updatePostPstateWithSctlr
      (fun p ctl => { p with SSBS := _get_SCTLRType_DSSBS ctl })) :=
    postPstate_updateSctlr_frame _ (fun _ _ => rfl)
  have wmte : Preserves pmask (updatePostPstate (fun p => { p with TCO := 1#1 })) :=
    postPstate_update_frame _ (fun _ => rfl)
  change Preserves pmask (do
    let u ← HaveUAOExt ()
    if u then updatePostPstate (fun p => { p with UAO := 0#1 }) else pure ()
    let b ← HaveBTIExt ()
    if b then
      updatePostPstate (fun p => { p with BTYPE := 0#2 })
      writeReg Register.BTypeNext 0#2
    else pure ()
    let ss ← HaveSSBSExt ()
    if ss then updatePostPstateWithSctlr (fun p ctl => { p with SSBS := _get_SCTLRType_DSSBS ctl })
        else pure ()
    let m ← HaveMTEExt ()
    if m then updatePostPstate (fun p => { p with TCO := 1#1 }) else pure ())
  simp only [Bind.bind]
  repeat' first
    | with_reducible assumption
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact btypeNext_mask _
    | intro value
  all_goals rfl

omit hMF in
private def pstateFp : Footprint :=
  ([PField.SS, .ALLINT, .D, .A, .I, .F, .IL, .PAN, .UAO, .BTYPE, .SSBS, .TCO].map .pstate) ++
  [.field .BTypeNext]

private theorem liftPostPstate {α : Type} {act : SailM α} (h : Preserves pmask act) :
    Preserves (fun s : State => postFootprint.restore default s.regs) act := by
  have eq (r : Regs) : pstateFp.restore default r = erasePostRegs r := by
    simp only [pstateFp, Footprint.restore, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.foldl_cons, List.foldl_nil, Loc.copy, PField.get, PField.set]
    rfl
  have h' : Preserves (fun s : State => pstateFp.restore default s.regs) act := by
    intro s
    simpa only [eq] using h s
  exact preserves_restore_mono (by decide) (by decide) (by decide) (by unfold Disj; decide) h'

public theorem p5A_post : Preserves (fun s : State => postFootprint.restore default s.regs) p5A :=
  liftPostPstate p5A_mask

public theorem p5N_post (b : Bool) : Preserves (fun s : State =>
    postFootprint.restore default s.regs) (p5N b) :=
  liftPostPstate (p5N_mask b)

public theorem p5M_post : Preserves (fun s : State => postFootprint.restore default s.regs) (p5M
    false) :=
  liftPostPstate p5M_mask

public theorem p5P_post (b : Bool) : Preserves (fun s : State =>
    postFootprint.restore default s.regs) (p5P b) :=
  liftPostPstate (p5P_mask b)

public theorem pstateTail_post : Preserves (fun s : State => postFootprint.restore default s.regs)
    pstateTail :=
  liftPostPstate pstateTail_mask

end IsaWitness.Std.Exception.Iesb
