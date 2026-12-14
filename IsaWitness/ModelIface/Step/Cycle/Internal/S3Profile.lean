/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3Profile
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3ExecSet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception
open IsaWitness.Std.UserView.CycleExecuteFrames

namespace IsaWitness.ModelIface.Step.S3Profile
set_option autoImplicit false

private def profAmbient : Footprint := CycleAmbient.tail

private theorem cycleAmbient_eq_cons : CycleAmbient = .bBitVec_32 ._EDSCR :: profAmbient := rfl

private theorem profAmbient_pairwise :
    profAmbient.Pairwise (fun a b => UserView.LocAlg.overlap a b = false) := by
  decide

private theorem profAmbient_execFrame_disjoint :
    ∀ k ∈ execFrameLocs, ∀ l ∈ profAmbient, UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem profAmbient_kmc_disjoint :
    ∀ k ∈ kmcLocs, ∀ l ∈ profAmbient, UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem profAmbient_translation_disjoint :
    ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ profAmbient,
      UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem profAmbient_it_disjoint :
    ∀ l ∈ profAmbient, UserView.LocAlg.overlap (.field .ShouldAdvanceIT) l = false := by
  decide +kernel

private theorem profAmbient_nonSec_disjoint :
    ∀ k ∈ ([.field .FeatureImpl, .bBitVec_64 .SCR_EL3] : List Loc),
      ∀ l ∈ profAmbient, UserView.LocAlg.overlap k l = false := by
  decide +kernel

private theorem entryRead_profAmbient_disjoint :
    ∀ k ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ profAmbient,
      UserView.LocAlg.overlap k l = false := by
  unfold Exception.Iesb.entryReadLocs
  decide +kernel

private theorem copy_edscr_self {a b : Regs}
    (h : b.bank_BitVec_32 ._EDSCR = a.bank_BitVec_32 ._EDSCR) :
    Loc.copy (.bBitVec_32 ._EDSCR) a b = b := by
  cases b
  simp only [Loc.copy] at h ⊢
  congr 1
  funext k
  by_cases hk : k = ._EDSCR
  · subst hk; simp only [RegMap.set, ↓reduceIte, h]
  · simp only [RegMap.set, hk, ↓reduceIte]

private theorem agree_b64 {ls : List Loc} {a b : Regs} (h : Agree ls a b)
    (k : Bank_BitVec_64) (hk : .bBitVec_64 k ∈ ls) :
    a.bank_BitVec_64 k = b.bank_BitVec_64 k := by
  have hc := congrArg (fun r : Regs => r.bank_BitVec_64 k) (h _ hk)
  simpa only [Loc.copy, RegMap.set, ↓reduceIte] using hc

private theorem agree_b32 {ls : List Loc} {a b : Regs} (h : Agree ls a b)
    (k : Bank_BitVec_32) (hk : .bBitVec_32 k ∈ ls) :
    a.bank_BitVec_32 k = b.bank_BitVec_32 k := by
  have hc := congrArg (fun r : Regs => r.bank_BitVec_32 k) (h _ hk)
  simpa only [Loc.copy, RegMap.set, ↓reduceIte] using hc

private theorem agree_bBool {ls : List Loc} {a b : Regs} (h : Agree ls a b)
    (k : Bank_Bool) (hk : .bBool k ∈ ls) :
    a.bank_Bool k = b.bank_Bool k := by
  have hc := congrArg (fun r : Regs => r.bank_Bool k) (h _ hk)
  simpa only [Loc.copy, RegMap.set, ↓reduceIte] using hc

private theorem agree_field_fi {ls : List Loc} {a b : Regs} (h : Agree ls a b)
    (hk : .field .FeatureImpl ∈ ls) : a.FeatureImpl = b.FeatureImpl := by
  have hc := congrArg (fun r : Regs => r.FeatureImpl) (h _ hk)
  simpa only [Loc.copy] using hc

theorem execFrame_of_agree {r r' : Regs} (h : Agree execFrameLocs r r')
    (he : ExecFrame r) : ExecFrame r' := by
  have e1 : r'.FeatureImpl = r.FeatureImpl := (agree_field_fi h (by simp [execFrameLocs])).symm
  have e2 : r'.«__ThisInstrEnc» = r.«__ThisInstrEnc» := by
    have := congrArg (fun q : Regs => q.«__ThisInstrEnc»)
      (h (.field .«__ThisInstrEnc») (by simp [execFrameLocs]))
    simpa [Loc.copy] using this.symm
  have e3 : Register.__max_implemented_sveveclen.get r' =
      Register.__max_implemented_sveveclen.get r := by
    have := congrArg (fun q : Regs => q.bank_Int .__max_implemented_sveveclen)
      (h (.bInt .__max_implemented_sveveclen) (by simp [execFrameLocs]))
    simpa [Loc.copy, RegMap.set] using this.symm
  have e4 : Register.__max_implemented_smeveclen.get r' =
      Register.__max_implemented_smeveclen.get r := by
    have := congrArg (fun q : Regs => q.bank_Int .__max_implemented_smeveclen)
      (h (.bInt .__max_implemented_smeveclen) (by simp [execFrameLocs]))
    simpa [Loc.copy, RegMap.set] using this.symm
  obtain ⟨h1, h3⟩ := he
  refine ⟨?_, ?_⟩
  · have hf : ∀ f, featureAt r' f = featureAt r f := fun f => by simp only [featureAt, e1]
    unfold CycleSynchronousEntryConfig IsaWitness.Std.Exception.EntryLivenessConfig
      IsaWitness.Std.Regime.noAArch32Above ImplementationParametersWellFormed
      maximumNonStreamingVectorLength at h1 ⊢
    simpa only [hf, e3, e4] using h1
  · unfold ThisInstrA64 at h3 ⊢
    rw [e2]; exact h3

theorem kmc_of_agree {r r' : Regs} (h : Agree kmcLocs r r')
    (k : KernelMaintainedCfg r) : KernelMaintainedCfg r' := by
  have e32 : ∀ key, Loc.bBitVec_32 key ∈ kmcLocs → r'.bank_BitVec_32 key = r.bank_BitVec_32 key :=
    fun key hm => (agree_b32 h key hm).symm
  have e64 : ∀ key, Loc.bBitVec_64 key ∈ kmcLocs → r'.bank_BitVec_64 key = r.bank_BitVec_64 key :=
    fun key hm => (agree_b64 h key hm).symm
  have eb : r'.bank_Bool .SPESampleInFlight = r.bank_Bool .SPESampleInFlight :=
    (agree_bBool h _ (by simp [kmcLocs])).symm
  have hf : r'.FeatureImpl = r.FeatureImpl := (agree_field_fi h (by simp [kmcLocs])).symm
  have a1 := e32 ._EDSCR (by simp [kmcLocs])
  have a2 := e32 .EDESR (by simp [kmcLocs])
  have a3 := e32 ._EDECCR (by simp [kmcLocs])
  have a4 := e32 .EDECR (by simp [kmcLocs])
  have b1 := e64 .OSECCR_EL1 (by simp [kmcLocs])
  have b2 := e64 .MDSCR_EL1 (by simp [kmcLocs])
  have b3 := e64 .PMBLIMITR_EL1 (by simp [kmcLocs])
  have b4 := e64 .PMSCR_EL1 (by simp [kmcLocs])
  have b5 := e64 .PMSCR_EL2 (by simp [kmcLocs])
  have b6 := e64 .BRBCR_EL1 (by simp [kmcLocs])
  have b7 := e64 .BRBCR_EL2 (by simp [kmcLocs])
  obtain ⟨atoms, edscr, mair, e0pd1⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    have h0 := atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      simpa only [Atom.holds, a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, eb] using h0
  · simpa only [Atom.holds, a1] using edscr
  · have m1 : Register.MAIR_EL1.get r' = Register.MAIR_EL1.get r :=
      e64 .MAIR_EL1 (by simp [kmcLocs])
    have m2 : Register.MAIR_EL2.get r' = Register.MAIR_EL2.get r :=
      e64 .MAIR_EL2 (by simp [kmcLocs])
    have m3 : Register.MAIR_EL3.get r' = Register.MAIR_EL3.get r :=
      e64 .MAIR_EL3 (by simp [kmcLocs])
    have hfa : ∀ f, featureAt r' f = featureAt r f := fun f => by simp only [featureAt, hf]
    unfold MairEncodingsWellFormed MairByteOk at mair ⊢
    simpa only [m1, m2, m3, hfa] using mair
  · unfold EL0E0pd1 at e0pd1 ⊢
    have s3 := e64 .SCR_EL3 (by simp [kmcLocs])
    have h2 := e64 .HCR_EL2 (by simp [kmcLocs])
    have t1 := e64 .TCR_EL1 (by simp [kmcLocs])
    have t2 := e64 .TCR_EL2 (by simp [kmcLocs])
    have sc := e32 .SCR (by simp [kmcLocs])
    simpa only [featureAt, hf, s3, h2, t1, t2, sc] using e0pd1

theorem profile_ok_pf [IsaWitness.ModelIface.Step.StepFacts]
    [hPO : IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hCfgLocal : ∀ (s t : State) (va : BitVec 64),
      Agree ArchFacts.translationControlLocs s.regs t.regs →
      Translate.cfgAt t va = Translate.cfgAt s va)
    {W : Footprint} {sX u : State}
    (hWd : W.Pairwise Exception.Disj) (hI : ExecInvW W sX u)
    (op : ProfOp) (hAmb : ∀ l ∈ CycleAmbient.tail, l ∈ W) :
    ∃ t, (Call.profile op).run u = .ok () t ∧ ExecInvW W sX t := by
  have hW : ExecW sX u := hI.1.1
  obtain ⟨t, hrun, hmem, htags, hev, _, hrest⟩ :=
    hPO.profileOff u op hW.1.1.off hW.1.1.user
  have hdbg : readinessDebug t = readinessDebug u :=
    hPO.call_profile_readinessDebug_of_off hW.1.1.off op hrun
  have hedscr : t.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR :=
    congrArg Prod.fst hdbg
  have hprof : profAmbient.restore u.regs t.regs = u.regs := by
    rw [cycleAmbient_eq_cons] at hrest
    simpa only [Footprint.restore, List.foldl_cons, copy_edscr_self hedscr] using hrest
  let g : Regs → Regs := fun r => profAmbient.restore t.regs r
  have hfr : profAmbient.Frames g := by
    intro r
    change profAmbient.restore r (profAmbient.restore t.regs r) = r
    rw [Exception.restore_restore profAmbient profAmbient_pairwise r t.regs r,
      Exception.restore_self profAmbient r]
  have hgu : g u.regs = t.regs := by
    change profAmbient.restore t.regs u.regs = t.regs
    rw [← hprof, Exception.restore_restore profAmbient profAmbient_pairwise t.regs u.regs t.regs,
      Exception.restore_self profAmbient t.regs]
  have dis : ∀ {ls : List Loc},
      (∀ k ∈ ls, ∀ l ∈ profAmbient, UserView.LocAlg.overlap k l = false) →
      Agree ls u.regs t.regs := fun hd k hk => by
    rw [← hgu]
    exact UserView.LocAlg.agreeAt_symm (UserView.LocAlg.frames_unchanged hfr (hd k hk) u.regs)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hW
  have h1' : CycleExecReady t := by
    have hStepT : StepReady t := stepReady_of_quiet h1.1 hmem htags hev hrest hdbg
    have hAgNS := dis profAmbient_nonSec_disjoint
    have hFI : t.regs.FeatureImpl = u.regs.FeatureImpl :=
      (agree_field_fi hAgNS (by simp)).symm
    have hSCR : t.regs.bank_BitVec_64 .SCR_EL3 = u.regs.bank_BitVec_64 .SCR_EL3 :=
      (agree_b64 hAgNS .SCR_EL3 (by simp)).symm
    have hNST : NonSecureCycle t.regs := by
      obtain ⟨hRme, hEl3, hNs⟩ := h1.2
      refine ⟨?_, ?_, ?_⟩
      · simpa only [featureAt, hFI] using hRme
      · simpa only [Regime.haveEL, featureAt, hFI] using hEl3
      · simpa only [Register.SCR_EL3, Regs.ref_BitVec_64, hSCR] using hNs
    exact ⟨hStepT, hNST⟩
  have h2' : ExecFrame t.regs := execFrame_of_agree (dis profAmbient_execFrame_disjoint) h2
  have h3' : KernelMaintainedCfg t.regs := kmc_of_agree (dis profAmbient_kmc_disjoint) h3
  have h4' : Register.ShouldAdvanceIT.get t.regs = false := by
    have a := dis (ls := [.field .ShouldAdvanceIT]) (by simpa using profAmbient_it_disjoint)
    have h := congrArg (fun q : Regs => q.ShouldAdvanceIT) (a _ (List.mem_singleton_self _))
    simp only [Loc.copy] at h
    rw [show Register.ShouldAdvanceIT.get t.regs = Register.ShouldAdvanceIT.get u.regs from h.symm]
    exact h4
  have h5' : ∀ va, Translate.cfgAt t va = Translate.cfgAt sX va := fun va => by
    rw [← h5 va]
    have hreg : Translate.cfgAt t va = Translate.cfgAt { u with regs := t.regs } va :=
      (Translate.Proof.cfgAt_regs_only t { u with regs := t.regs } va rfl).symm
    rw [hreg]
    exact hCfgLocal u { u with regs := t.regs } va (dis profAmbient_translation_disjoint)
  have h6' : Cycle.TakenInv sX t := by
    have hmo : Translate.memOf t = Translate.memOf u := by unfold Translate.memOf; rw [hmem]
    obtain ⟨htag, hloc, hflag, hdom⟩ := h6
    exact ⟨htags.trans htag, fun a ha => hloc a (hmem ▸ ha),
      fun va c acc hc d hd => hmo ▸ hflag va c acc hc d hd, fun a ha => hmem ▸ hdom a ha⟩
  have hEW : ExecW sX t := ⟨h1', h2', h3', h4', h5', h6'⟩
  have hAgree : Agree Exception.Iesb.entryReadLocs sX.regs t.regs := fun k hk =>
    UserView.LocAlg.agreeAt_trans (hI.1.2 k hk) (dis entryRead_profAmbient_disjoint k hk)
  have hRes : W.restore sX.regs t.regs = sX.regs :=
    hRM.restore_trans hWd _ _ _ hI.2 (hRM.restore_frame_mono hAmb hprof)
  exact ⟨t, hrun, ⟨⟨hEW, hAgree⟩, hRes⟩⟩

end IsaWitness.ModelIface.Step.S3Profile
