/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.PcTrace
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldReads
public import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesEarly
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-! E1 assembly: each EntryQ.Reads clause has a witness along an observed entry (features, SCTLR,
VBAR, and the
guarded exception class). -/
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem q_pan (s : State) : ∃ b, Query (HavePANExt ()) s b := by
  unfold Query; simp [HavePANExt, isFeatureImplemented_run]
theorem q_uao (s : State) : ∃ b, Query (HaveUAOExt ()) s b := by
  unfold Query; simp [HaveUAOExt, isFeatureImplemented_run]
theorem q_ssbs (s : State) : ∃ b, Query (HaveSSBSExt ()) s b := by
  unfold Query; simp [HaveSSBSExt, isFeatureImplemented_run]
theorem q_mte (s : State) : ∃ b, Query (HaveMTEExt ()) s b := by
  unfold Query; simp [HaveMTEExt, isFeatureImplemented_run]
theorem q_gcs (s : State) : ∃ b, Query (HaveGCS ()) s b := by
  unfold Query; simp [HaveGCS, isFeatureImplemented_run]
theorem q_nv2 (s : State) : ∃ b, Query (HaveNV2Ext ()) s b := by
  unfold Query; simp [HaveNV2Ext, isFeatureImplemented_run]

theorem q_sctlr (el : BitVec 2) (s : State) (hne : el ≠ 0#2) : ∃ v, QueryD (SCTLR_read el) s v :=
  ⟨_, _, sctlr_entry_run el s (by simpa [EL0] using hne), rfl, rfl, rfl, rfl⟩

source_projection_frame vb_rmte : fun (el : BitVec 2) => VBAR_read el using rmte
source_projection_frame ec_rmte : fun (x : Exception) (el : BitVec 2) =>
    AArch64_ExceptionClass x el using rmte

theorem q_vbar_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s :
    State)
    (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) : ∃ v, QueryD (VBAR_read el) s v := by
  obtain ⟨vo, uv, u6, hEL, hv, hvt, -, -⟩ := takeException_vecTail_of_segment el rec ret off s hc hq
      e t h
  obtain ⟨w, ua, -, -, -, -, hw, -⟩ := vecTail_pc vo uv u6 hvt
  have hs : S1TranslationRegime__1 () uv = .ok el uv := by
    have h0 : (el != EL0) = true := by
      simp only [EL0, bne_iff_ne, ne_eq]; exact hc.el_ne0
    simp [S1TranslationRegime__1, S1TranslationRegime, bind, EStateM.bind, readReg, PreSail.readReg,
        get, getThe,
      MonadStateOf.get, EStateM.get, hEL, h0, pure, EStateM.pure]
  simp only [VBAR_read__1, bind, EStateM.bind, hs] at hw
  simp only [vbarB, Prod.mk.injEq] at hv
  exact ⟨w, queryD_transfer _ (vb_rmte el) uv s w ua (vb_congr el uv s hv.2.2 hv.1 hv.2.1) hw⟩

theorem q_vbar (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) : ∃ v, QueryD (VBAR_read el) s
        v :=
  q_vbar_of_segment el rec ret off s (hc.iesb) hq e t
    (takeException_seg2 el rec ret off s hc e t h)

theorem q_ec_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s :
    State)
    (_hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) (hrep : reports rec = true) :
    ∃ v, QueryD (AArch64_ExceptionClass (entryExc el rec (featureAt s.regs .FEAT_NV2)).exceptype el)
        s v := by
  obtain ⟨s2, u, h2r, hmz, hs2⟩ := h
  have hou : osec u = osec s := by
    have := mz_osec el s2; rw [hmz] at this; exact this.trans (by simp [osec, h2r])
  have hru : ecRead u = ecRead s := by
    have := mz_ecRead el s2; rw [hmz] at this; exact this.trans (by simp [ecRead, h2r])
  have hf : featureAt u.regs .FEAT_NV2 = featureAt s.regs .FEAT_NV2 := by
    have : u.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.2.1) hru
    simp only [featureAt, this]
  obtain ⟨v, w, w', hrw, hec, -⟩ := seg2_esr el rec ret off u t e (by rw [hou]; exact hq) hrep hs2
  rw [hf] at hec
  have hws : ecRead w = ecRead s := hrw.trans hru
  exact ⟨v, queryD_transfer _ (ec_rmte _ el) w s v w'
    (ec_congr _ el w s (congrArg (fun p => p.1.EL) hws) (congrArg (fun p => p.1.nRW) hws)
      (congrArg (fun p => p.2.1) hws) (congrArg (fun p => p.2.2) hws)) hec⟩

theorem q_ec (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) (hrep : reports rec = true) :
    ∃ v, QueryD (AArch64_ExceptionClass (entryExc el rec (featureAt s.regs .FEAT_NV2)).exceptype el)
        s v :=
  q_ec_of_segment el rec ret off s (hc.iesb) hq e t
    (takeException_seg2 el rec ret off s hc e t h) hrep

end IsaWitness.Std.Exception
