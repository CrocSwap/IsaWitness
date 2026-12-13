/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames.Lo32
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Reads
public import IsaWitness.ModelIface.Arch.Exception.Internal.EsrTrace

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (EntryQ field reads, assembled): along an observed entry, each of the five field conditions
holds as a `QueryD`
at the state `EntryQ.Reads` names. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

omit hMF in
/-- The non-PSTATE part of `cfg`. -/
def cfgR (s : State) := (cfg s).2.2
source_projection_frame head5_cfgR : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int)
  (spsr : BitVec 64) => head5 el rec ret off false false vo spsr using cfgR

theorem cfg_regs (a b : State) (h : a.regs = b.regs) : cfg a = cfg b := by simp only [cfg, h]

theorem takeException_fieldReads_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec
    64) (off : Int) (s : State)
    (_hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) :
    (∃ b, QueryD (nvAdjCond el) s b) ∧
    (s.regs.PSTATE.EL.toNat < el.toNat → ∃ b, QueryD (lowerUsing32 el) s b) ∧
    (Query (HaveGCS ()) s true → s.regs.PSTATE.EL = el → ∃ b, QueryD (GetCurrentEXLOCKEN ()) s b) ∧
    (∃ b, QueryD (nmiCond el) (entryView el s) b) ∧
    (∃ b, QueryD panCond (entryView el s) b) := by
  obtain ⟨s2, u, h2r, hmz, hs2⟩ := h
  have cu : cfg u = cfg s := by
    have := mz_cfg el s2; rw [hmz] at this; exact this.trans (cfg_regs _ _ h2r)
  have hou : osec u = osec s := by
    have := mz_osec el s2; rw [hmz] at this; exact this.trans (by simp [osec, h2r])
  have hs := hs2
  rw [seg2_vo] at hs
  obtain ⟨vo, u3, hvo, hs⟩ := bind_user hs (voBlock_noUser el off u)
  rw [seg3_spsr] at hs
  obtain ⟨spsr, u3', hsp, hs⟩ := bind_user hs (spsrBlock_noUser el rec u3)
  have c3 : cfg u3 = cfg u := by have := voBlock_cfg el off u; rw [hvo] at this; exact this
  have c3' : cfg u3' = cfg u3 := by have := spsrBlock_cfg el rec u3; rw [hsp] at this; exact this
  simp only [bind, EStateM.bind, pure, EStateM.pure, HaveNV2Ext, isFeatureImplemented_run] at hs
  obtain ⟨rec', hs⟩ : ∃ rec' : ExceptionRecord,
      seg4 el rec' ret off false false vo spsr u3' = .error (.User e) t := ⟨_, hs⟩
  rw [seg4_split] at hs
  obtain ⟨_, u4, hpre, hs⟩ := bind_user hs (seg4pre_noUser el rec' ret vo u3')
  have c4 : cfg u4 = cfg u3' := by
      have := seg4pre_cfg el rec' ret vo u3'; rw [hpre] at this; exact this
  rw [seg5_split] at hs
  obtain ⟨_, u5, hh5, hs⟩ := bind_user hs (head5_noUser el rec' ret off vo spsr u4)
  obtain ⟨_, u6, hp5, -⟩ := bind_user hs (post5_noUser el rec' ret off vo spsr u5)
  have c4s : cfg u4 = cfg s := c4.trans (c3'.trans (c3.trans cu))
  have c5v : cfg u5 = cfg (entryView el s) := by
    obtain ⟨uu, -, hp, -, -⟩ := head5_vals el rec' ret off false vo spsr u4 u5 hh5
    have r5 : cfgR u5 = cfgR u4 := by
        have := head5_cfgR el rec' ret off vo spsr u4; rw [hh5] at this; exact this
    have rs : cfgR u5 = cfgR s := r5.trans (congrArg (fun p => p.2.2) c4s)
    apply cfg_entryView el u5 s
    · rw [hp]
    · rw [hp]
    · exact congrArg (fun p => p.1) rs
    · exact congrArg (fun p => p.2) rs
  obtain ⟨⟨ua, b, ub, ca, hb⟩, ⟨uc, c, ud, cc, hcnd⟩⟩ := post5_reads el rec' ret off false vo spsr
      u5 u6 hp5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨psr, ua, b, ub, -, ca, hb, -⟩ := spsrBlock_nv el rec u3 spsr u3' hsp
    exact ⟨b, nva_queryD el ua s (ca.trans (c3.trans cu)) b ub hb⟩
  · intro hlt
    have hEL : u.regs.PSTATE.EL = s.regs.PSTATE.EL := congrArg (fun p => p.1) cu
    obtain ⟨hl, -⟩ := voBlock_lo el off u vo u3 hvo
    obtain ⟨ua, b, ub, ca, hb, -⟩ := hl (hEL ▸ hlt)
    exact ⟨b, lo32_queryD el ua s (ca.trans cu) b ub hb⟩
  · intro hg hel
    have hF : u4.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.2.2.1) c4s
    have hg4 : HaveGCS () u4 = .ok true u4 := by
      have := hg; unfold Query at this
      simp only [HaveGCS, isFeatureImplemented_run] at this ⊢
      injection this with hv; rw [show featureAt u4.regs .FEAT_GCS = featureAt s.regs .FEAT_GCS by
        simp only [featureAt, hF], hv]
    have hel4 : u4.regs.PSTATE.EL = el := (congrArg (fun p => p.1) c4s).trans hel
    rw [head5_split] at hh5
    obtain ⟨_, ug, hg5, -⟩ := bind_ok hh5
    obtain ⟨b, ub, hb, -⟩ := gcs5_exl el u4 ug hg5 hg4 hel4
    exact ⟨b, exl_queryD u4 s c4s b ub hb⟩
  · exact ⟨b, nmi_queryD el ua _ (ca.trans c5v) b ub hb⟩
  · exact ⟨c, pan_queryD uc _ (cc.trans c5v) c ud hcnd⟩

theorem takeException_fieldReads (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off :
    Int) (s : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    (∃ b, QueryD (nvAdjCond el) s b) ∧
    (s.regs.PSTATE.EL.toNat < el.toNat → ∃ b, QueryD (lowerUsing32 el) s b) ∧
    (Query (HaveGCS ()) s true → s.regs.PSTATE.EL = el → ∃ b, QueryD (GetCurrentEXLOCKEN ()) s b) ∧
    (∃ b, QueryD (nmiCond el) (entryView el s) b) ∧
    (∃ b, QueryD panCond (entryView el s) b) :=
  takeException_fieldReads_of_segment el rec ret off s (hc.iesb) hq e t
    (takeException_seg2 el rec ret off s hc e t h)
end IsaWitness.Std.Exception
end
