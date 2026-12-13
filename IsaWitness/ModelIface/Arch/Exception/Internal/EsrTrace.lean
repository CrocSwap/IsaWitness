/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.EsrTrace
import IsaWitness.ModelIface.Arch.Exception.Defs.EsrTrace
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Exception.Internal.EsrVal
public import IsaWitness.ModelIface.Arch.Exception.Internal.EcCongr
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (ESR clause): an observed exception of entry ends with `ESR_ELx = esrValue q rec`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000

source_projection_frame mz_ecRead : fun (el : BitVec 2) => MaybeZeroSVEUppers el using ecRead
source_projection_frame voBlock_ecRead : fun (el : BitVec 2) (off : Int) =>
    voBlock el off using ecRead
source_projection_frame spsrBlock_ecRead : fun (el : BitVec 2) (rec : ExceptionRecord) =>
    spsrBlock el rec using ecRead

source_projection_frame repTail_esr : fun (rec : ExceptionRecord) (el : BitVec 2) =>
    repTail rec el using esrB
source_projection_frame seg4brbe_esr : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (vo : Int) =>
  seg4brbe el rec ret vo using esrB
source_projection_frame head5_esr : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int)
  (spsr : BitVec 64) => head5 el rec ret off false false vo spsr using esrB
source_projection_frame post5_esr : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int)
  (spsr : BitVec 64) => post5 el rec ret off false false vo spsr using esrB

theorem esr_of_esrB (el : BitVec 2) (a b : State) (h : esrB a = esrB b) :
    a.regs.bank_BitVec_64 (esrOf el) = b.regs.bank_BitVec_64 (esrOf el) := by
  simp only [esrB, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold esrOf; split <;> assumption

/-- ESR through `seg2`: the class is the one computed at any state with `u`'s `ecRead` fields. -/
theorem seg2_esr (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (u t : State)
    (e : exception) (hq : (osec u).extractLsb' 0 32 = 0#32) (hrep : reports rec = true)
    (h : seg2 el rec ret off false false u = .error (.User e) t) :
    ∃ (v : Int × BitVec 1) (w w' : State), ecRead w = ecRead u ∧
      AArch64_ExceptionClass (entryExc el rec (featureAt u.regs .FEAT_NV2)).exceptype el w = .ok v
          w' ∧
      t.regs.bank_BitVec_64 (esrOf el) = esrWord (entryExc el rec (featureAt u.regs .FEAT_NV2)) v :=
          by
  rw [seg2_vo] at h
  obtain ⟨vo, u3, hvo, h⟩ := bind_user h (voBlock_noUser el off u)
  rw [seg3_spsr] at h
  obtain ⟨spsr, u3', hsp, h⟩ := bind_user h (spsrBlock_noUser el rec u3)
  have hr3 : ecRead u3' = ecRead u := by
    have a1 := voBlock_ecRead el off u; rw [hvo] at a1
    have a2 := spsrBlock_ecRead el rec u3; rw [hsp] at a2
    exact a2.trans a1
  have hf3 : featureAt u3'.regs .FEAT_NV2 = featureAt u.regs .FEAT_NV2 := by
    have : u3'.regs.FeatureImpl = u.regs.FeatureImpl := congrArg (fun p => p.2.1) hr3
    simp only [featureAt, this]
  simp only [bind, EStateM.bind, pure, EStateM.pure, HaveNV2Ext, isFeatureImplemented_run] at h
  obtain ⟨rec', hrec, h⟩ : ∃ rec' : ExceptionRecord, rec' = entryExc el rec (featureAt u.regs
      .FEAT_NV2) ∧
      seg4 el rec' ret off false false vo spsr u3' = .error (.User e) t := ⟨_, by rw [← hf3]; rfl,
          h⟩
  have hrep' : reports rec' = true := by
    rw [hrec]; unfold entryExc; split
    · rfl
    · exact hrep
  rw [seg4_split] at h
  obtain ⟨_, u4, hpre, h⟩ := bind_user h (seg4pre_noUser el rec' ret vo u3')
  rw [seg4pre_split] at hpre
  obtain ⟨_, u4a, hrp, hbr⟩ := bind_ok hpre
  have hrp' : AArch64_ReportException rec' el u3' = .ok () u4a := by
    have : (!((rec'.exceptype == .Exception_IRQ) || (rec'.exceptype == .Exception_FIQ))) = true :=
        hrep'
    simpa [seg4rep, this] using hrp
  rw [report_split] at hrp'
  obtain ⟨_, u4h, hh, ht⟩ := bind_ok hrp'
  obtain ⟨v, w, w', hw, hec, -, hesr⟩ := repHead_esr rec' el u3' u4h hh
  rw [seg5_split] at h
  obtain ⟨_, u5, hh5, h⟩ := bind_user h (head5_noUser el rec' ret off vo spsr u4)
  obtain ⟨_, u6, hp5, h⟩ := bind_user h (post5_noUser el rec' ret off vo spsr u5)
  have ho6 : osec u6 = osec u := by
    have a1 := voBlock_osec el off u; rw [hvo] at a1
    have a2 := spsrBlock_osec el rec u3; rw [hsp] at a2
    have a3 := seg4pre_osec el rec' ret vo u3'; rw [seg4pre_split] at a3; rw [hpre] at a3
    have a4 := head5_osec el rec' ret off vo spsr u4; rw [hh5] at a4
    have a5 := post5_osec el rec' ret off vo spsr u5; rw [hp5] at a5
    exact a5.trans (a4.trans (a3.trans (a2.trans a1)))
  have hq6 : (u6.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32 := by
    have : u6.regs.bank_BitVec_64 .OSECCR_EL1 = osec u := ho6
    rw [this]; exact hq
  obtain ⟨hcn, hck⟩ := catch_quiet u6 hq6
  simp only [catchEoi] at h
  rcases bind_error h with hk | ⟨_, u7, hc7, heoi⟩
  · exact absurd hk (hcn e t)
  · have ht7 : t = u7 := by
      simp [EndOfInstruction, PreSail.sailThrow, sailThrow, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw] at heoi
      exact heoi.2.symm
    subst ht7
    have hr7 : t.regs = u6.regs := congrArg Prod.fst (hck t hc7)
    have e1 := repTail_esr rec' el u4h; rw [ht] at e1
    have e2 := seg4brbe_esr el rec' ret vo u4a; rw [hbr] at e2
    have e3 := head5_esr el rec' ret off vo spsr u4; rw [hh5] at e3
    have e4 := post5_esr el rec' ret off vo spsr u5; rw [hp5] at e4
    have hw3 : w.regs = u3'.regs := hw
    refine ⟨v, w, w', ?_, by rw [← hrec]; exact hec, ?_⟩
    · simp only [ecRead, hw3]; exact hr3
    · rw [hr7, ← hrec]
      have := esr_of_esrB el _ _ (e4.trans (e3.trans (e2.trans e1)))
      exact this.trans hesr

/-- **E1 (ESR clause).** Under the ordinary-entry context and `CatchQuiet`, an observed exception of
entry that reports
leaves `ESR_ELx = esrValue q rec`, for the class and NV2 results `q` read at the pre-state. -/
theorem takeException_esr_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off
    : Int) (s : State)
    (_hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (q : EntryQ) (hN : Query (HaveNV2Ext ()) s q.nv2)
    (hE : QueryD (AArch64_ExceptionClass (entryExc el rec q.nv2).exceptype el) s (q.ec, q.il))
    (hrep : reports rec = true) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) :
    t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec := by
  obtain ⟨s2, u, h2r, hmz, hs2⟩ := h
  have hou : osec u = osec s := by
    have := mz_osec el s2; rw [hmz] at this; exact this.trans (by simp [osec, h2r])
  have hru : ecRead u = ecRead s := by
    have := mz_ecRead el s2; rw [hmz] at this; exact this.trans (by simp [ecRead, h2r])
  have hnv : featureAt u.regs .FEAT_NV2 = q.nv2 := by
    have hf : u.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.2.1) hru
    have : featureAt s.regs .FEAT_NV2 = q.nv2 := query_feat _ _ _ hN
    simpa only [featureAt, hf] using this
  obtain ⟨v, w, w', hrw, hec, hesr⟩ := seg2_esr el rec ret off u t e (by rw [hou]; exact hq) hrep
      hs2
  rw [hnv] at hec hesr
  have hws : ecRead w = ecRead s := hrw.trans hru
  obtain ⟨t0, ht0, -⟩ := hE
  obtain ⟨b', hb'⟩ := ec_congr _ el s w (congrArg (fun p => p.1.EL) hws).symm
    (congrArg (fun p => p.1.nRW) hws).symm (congrArg (fun p => p.2.1) hws).symm
    (congrArg (fun p => p.2.2) hws).symm _ _ ht0
  rw [hec] at hb'
  have hv : v = (q.ec, q.il) := by
    have := congrArg (fun r : EStateM.Result (Sail.Error exception) State (Int × BitVec 1) =>
      match r with | .ok a _ => some a | .error _ _ => none) hb'
    simpa using this
  rw [hesr, hv, esrWord_eq]
  have hs : ∀ r : ExceptionRecord, r.syndrome = rec.syndrome → r.syndrome2 = rec.syndrome2 →
      esrValue q r = esrValue q rec := by
    intro r h1 h2; simp only [esrValue, h1, h2]
  apply hs <;> (unfold entryExc; split <;> rfl)

theorem takeException_esr (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s :
    State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (q : EntryQ) (hN : Query (HaveNV2Ext ()) s q.nv2)
    (hE : QueryD (AArch64_ExceptionClass (entryExc el rec q.nv2).exceptype el) s (q.ec, q.il))
    (hrep : reports rec = true) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec :=
  takeException_esr_of_segment el rec ret off s (hc.iesb) hq q hN hE hrep e t
    (takeException_seg2 el rec ret off s hc e t h)

end IsaWitness.Std.Exception
