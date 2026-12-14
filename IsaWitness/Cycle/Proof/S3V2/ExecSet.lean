/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.RunOK
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.Arch.Interface.Facts
import IsaWitness.Cycle.Proof.S3V2.TakenInv

@[expose] public noncomputable section
/-! # IsaWitness.Cycle.Proof.S3V2.ExecSet

Discharges `S3V2Top.Leaves.prog_runOK_execInvTS_sets` (with D882 `Prog.FramesOK`) using
`Step.S3ExecSet.Facts`, `RestoreComposeMono.Facts`, `FetchTransport.Facts`,
`ArchFacts.cfgAtControlLocal`, `TakenInv.takenInv_congr'`, and `RunOK.prog_runOK_quietTS_args_sets`.
-/
set_option autoImplicit false

namespace IsaWitness.Std.Cycle.Proof.S3V2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hRCM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

private def noGprZ (k : Loc) : Bool :=
  match k with
  | .gpr _ => false
  | .z _ => false
  | .vlow _ => false
  | _ => true

private theorem overlap_noGprZ_gpr {k : Loc} (hk : noGprZ k = true) (i : Fin 31) :
    LocAlg.overlap k (.gpr i) = false := by
  cases k <;> simp [noGprZ, LocAlg.overlap] at hk ⊢

private theorem overlap_noGprZ_z {k : Loc} (hk : noGprZ k = true) (i : Fin 32) :
    LocAlg.overlap k (.z i) = false := by
  cases k <;> simp [noGprZ, LocAlg.overlap] at hk ⊢

private theorem disjoint_s3DataLocs_of_bool (ls : List Loc)
    (h1 : ls.all noGprZ = true)
    (h2 : ls.all (fun k => censusDataLocs.all (fun l => !LocAlg.overlap k l)) = true) :
    ∀ k ∈ ls, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false := by
  intro k hk l hl
  have hng : noGprZ k = true := List.all_eq_true.mp h1 k hk
  have hc : ∀ l' ∈ censusDataLocs, LocAlg.overlap k l' = false := by
    have := List.all_eq_true.mp h2 k hk
    intro l' hl'
    simpa using List.all_eq_true.mp this l' hl'
  rw [s3DataLocs_eq] at hl
  simp only [List.mem_append, List.mem_map] at hl
  rcases hl with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | hmem
  · exact overlap_noGprZ_gpr hng i
  · exact overlap_noGprZ_z hng i
  · exact hc l hmem

private theorem disjoint_s3DataLocs_split (ls : List Loc) (n : Nat)
    (hA : ∀ k ∈ ls.take n, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false)
    (hB : ∀ k ∈ ls.drop n, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false) :
    ∀ k ∈ ls, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false := by
  intro k hk
  rw [← List.take_append_drop n ls, List.mem_append] at hk
  exact hk.elim (hA k) (hB k)

private def readyLocs : List Loc :=
  S3Narrow.branchReads ++ readyEqLocs ++ [.field .Branchtypetaken]

private theorem s3DataLocs_ready_disjoint :
    ∀ k ∈ readyLocs, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false :=
  disjoint_s3DataLocs_split readyLocs 16
    (disjoint_s3DataLocs_of_bool _ (by decide) (by decide))
    (disjoint_s3DataLocs_of_bool _ (by decide) (by decide))

private theorem s3DataLocs_execFrame_disjoint :
    ∀ k ∈ execFrameLocs, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false :=
  disjoint_s3DataLocs_of_bool execFrameLocs (by decide) (by decide)

private theorem s3DataLocs_kmc_disjoint :
    ∀ k ∈ kmcLocs, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false :=
  disjoint_s3DataLocs_of_bool kmcLocs (by decide) (by decide)

private def okImplBool (k : Loc) : Bool :=
  match k with
  | .bBool b =>
      b != .SPESampleSubclassValid && b != .__ExclusiveMonitorSet &&
      b != .IsWFEsleep && b != .IsWFIsleep
  | _ => false

private theorem overlap_okImplBool_s3Data {k : Loc} (hk : okImplBool k = true) :
    ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false := by
  cases k with
  | bBool b =>
    intro l hl
    rw [s3DataLocs_eq] at hl
    simp only [List.mem_append, List.mem_map] at hl
    rcases hl with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | hmem
    · rfl
    · rfl
    · simp only [okImplBool, Bool.and_eq_true, bne_iff_ne] at hk
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
      simp only [censusDataLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;>
        first
        | rfl
        | exact beq_false_of_ne (fun h => h1 (Loc.bBool.inj h))
        | exact beq_false_of_ne (fun h => h2 (Loc.bBool.inj h))
        | exact beq_false_of_ne (fun h => h3 (Loc.bBool.inj h))
        | exact beq_false_of_ne (fun h => h4 (Loc.bBool.inj h))
  | _ => simp [okImplBool] at hk

private theorem s3DataLocs_implemented_disjoint :
    ∀ k ∈ ArchFacts.implementedLocs, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false := by
  have hall : ∀ ls : List Loc, ls.all okImplBool = true →
      ∀ k ∈ ls, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false :=
    fun ls h k hk => overlap_okImplBool_s3Data (List.all_eq_true.mp h k hk)
  exact disjoint_s3DataLocs_split ArchFacts.implementedLocs 100
    (hall _ (by decide))
    (disjoint_s3DataLocs_split _ 100 (hall _ (by decide)) (hall _ (by decide)))

private theorem s3DataLocs_translation_disjoint :
    ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false := by
  intro k hk
  unfold ArchFacts.translationControlLocs at hk
  rw [List.mem_append] at hk
  rcases hk with hk | hk
  · exact disjoint_s3DataLocs_split _ 24
      (disjoint_s3DataLocs_of_bool _ (by decide) (by decide))
      (disjoint_s3DataLocs_of_bool _ (by decide) (by decide))
      k hk
  · exact s3DataLocs_implemented_disjoint k hk

private theorem s3DataLocs_it_disjoint :
    ∀ l ∈ s3DataLocs, LocAlg.overlap (.field .ShouldAdvanceIT) l = false :=
  disjoint_s3DataLocs_of_bool [.field .ShouldAdvanceIT] (by decide) (by decide)
    (.field .ShouldAdvanceIT) (List.mem_singleton_self _)

private theorem agree_b32 {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (k : Bank_BitVec_32) (hk : Loc.bBitVec_32 k ∈ ls) :
    r.bank_BitVec_32 k = r'.bank_BitVec_32 k := by
  have := congrArg (fun q : Regs => q.bank_BitVec_32 k) (h (.bBitVec_32 k) hk)
  simpa [Loc.copy, RegMap.set] using this

private theorem agree_b64 {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (k : Bank_BitVec_64) (hk : Loc.bBitVec_64 k ∈ ls) :
    r.bank_BitVec_64 k = r'.bank_BitVec_64 k := by
  have := congrArg (fun q : Regs => q.bank_BitVec_64 k) (h (.bBitVec_64 k) hk)
  simpa [Loc.copy, RegMap.set] using this

private theorem agree_bBool {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (k : Bank_Bool) (hk : Loc.bBool k ∈ ls) :
    r.bank_Bool k = r'.bank_Bool k := by
  have := congrArg (fun q : Regs => q.bank_Bool k) (h (.bBool k) hk)
  simpa [Loc.copy, RegMap.set] using this

private theorem execFrame_frames_disjoint (fp : Footprint) (g : Regs → Regs) (fr : fp.Frames g)
    (hd : ∀ k ∈ execFrameLocs, ∀ l' ∈ fp, LocAlg.overlap k l' = false)
    (r : Regs) (h : ExecFrame r) : ExecFrame (g r) := by
  have ag : Agree execFrameLocs r (g r) := hES.agree_of_disjoint fr hd r
  have e1 : (g r).FeatureImpl = r.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (ag (.field .FeatureImpl) (by simp [execFrameLocs]))
    simpa [Loc.copy] using this.symm
  have e2 : (g r).«__ThisInstrEnc» = r.«__ThisInstrEnc» := by
    have := congrArg (fun q : Regs => q.«__ThisInstrEnc»)
      (ag (.field .«__ThisInstrEnc») (by simp [execFrameLocs]))
    simpa [Loc.copy] using this.symm
  have e3 : Register.__max_implemented_sveveclen.get (g r) =
      Register.__max_implemented_sveveclen.get r := by
    have := congrArg (fun q : Regs => q.bank_Int .__max_implemented_sveveclen)
      (ag (.bInt .__max_implemented_sveveclen) (by simp [execFrameLocs]))
    simpa [Loc.copy, RegMap.set] using this.symm
  have e4 : Register.__max_implemented_smeveclen.get (g r) =
      Register.__max_implemented_smeveclen.get r := by
    have := congrArg (fun q : Regs => q.bank_Int .__max_implemented_smeveclen)
      (ag (.bInt .__max_implemented_smeveclen) (by simp [execFrameLocs]))
    simpa [Loc.copy, RegMap.set] using this.symm
  obtain ⟨h1, h3⟩ := h
  refine ⟨?_, ?_⟩
  · have hf : ∀ f, featureAt (g r) f = featureAt r f := fun f => by simp only [featureAt, e1]
    unfold CycleSynchronousEntryConfig IsaWitness.Std.Exception.EntryLivenessConfig
      IsaWitness.Std.Regime.noAArch32Above ImplementationParametersWellFormed
      maximumNonStreamingVectorLength at h1 ⊢
    simpa only [hf, e3, e4] using h1
  · unfold ThisInstrA64 at h3 ⊢
    rw [e2]; exact h3

private theorem kmc_of_agree {r r' : Regs} (h : Agree kmcLocs r r') (k : KernelMaintainedCfg r) :
    KernelMaintainedCfg r' := by
  have e32 : ∀ key, Loc.bBitVec_32 key ∈ kmcLocs → r'.bank_BitVec_32 key = r.bank_BitVec_32 key :=
    fun key hm => (agree_b32 h key hm).symm
  have e64 : ∀ key, Loc.bBitVec_64 key ∈ kmcLocs → r'.bank_BitVec_64 key = r.bank_BitVec_64 key :=
    fun key hm => (agree_b64 h key hm).symm
  have eb : r'.bank_Bool .SPESampleInFlight = r.bank_Bool .SPESampleInFlight :=
    (agree_bBool h _ (by simp [kmcLocs])).symm
  have hf : r'.FeatureImpl = r.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl) (h (.field .FeatureImpl) (by simp [kmcLocs]))
    simpa [Loc.copy] using this.symm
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

private theorem cycleExecReady_frames_disjoint (fp : Footprint) (g : Regs → Regs) (fr : fp.Frames g)
    (s : State) (hd : ∀ k ∈ readyLocs, ∀ l' ∈ fp, LocAlg.overlap k l' = false)
    (phase : CycleExecReady s) : CycleExecReady { s with regs := g s.regs } := by
  have hd' : ∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l' ∈ fp,
      LocAlg.overlap k l' = false := fun k hk =>
    hd k (List.mem_append_left _ hk)
  have hb : LocAlg.AgreeAt (.field .Branchtypetaken) s.regs (g s.regs) :=
    hES.agree_of_disjoint fr
      (fun k hk => hd k (by
        rw [List.mem_singleton.mp hk]
        exact List.mem_append_right _ (List.mem_singleton_self _)))
      s.regs (.field .Branchtypetaken) (List.mem_singleton_self _)
  have hb' : (g s.regs).Branchtypetaken = s.regs.Branchtypetaken := by
    have := congrArg (fun q : Regs => q.Branchtypetaken) hb; simpa [Loc.copy] using this.symm
  refine hES.cycleExecReady_frames_value fp g fr s hd' ?_ phase
  unfold BttNotReset; rw [hb']; exact ((cycleExecReady_iff s).1 phase).1.btt

private theorem execW_set_data {sX : State} (g : State → Regs → Regs) (fp : Footprint)
    (hfp : ∀ l ∈ fp, l ∈ s3DataLocs) (fr : ∀ s, fp.Frames (g s)) (s : State) (h : ExecW sX s)
    (hCL : ArchFacts.CfgAtControlLocal) : ExecW sX { s with regs := g s s.regs } := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have dis : ∀ {ls : List Loc}, (∀ k ∈ ls, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false) →
      Agree ls s.regs (g s s.regs) :=
    fun hd => hES.agree_of_disjoint (fr s) (fun k hk l hl => hd k hk l (hfp l hl)) s.regs
  refine ⟨cycleExecReady_frames_disjoint fp (g s) (fr s) s
      (fun k hk l hl => s3DataLocs_ready_disjoint k hk l (hfp l hl)) h1,
    execFrame_frames_disjoint fp (g s) (fr s)
      (fun k hk l hl => s3DataLocs_execFrame_disjoint k hk l (hfp l hl)) s.regs h2,
    kmc_of_agree (dis s3DataLocs_kmc_disjoint) h3, ?_, ?_,
    IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_congr' (e := s) rfl rfl h6⟩
  · have a := dis (ls := [.field .ShouldAdvanceIT]) (by simpa using s3DataLocs_it_disjoint)
    have := congrArg (fun q : Regs => q.ShouldAdvanceIT) (a _ (List.mem_singleton_self _))
    simp only [Loc.copy] at this
    rw [show Register.ShouldAdvanceIT.get (g s s.regs) = Register.ShouldAdvanceIT.get s.regs from
      this.symm]
    exact h4
  · intro va
    rw [← h5 va]
    exact hCL s _ va (dis s3DataLocs_translation_disjoint)

private theorem execW_set_branch {sX : State} (g : State → Regs → Regs) (fp : Footprint)
    (hB : BranchSetOK g fp) (fr : ∀ s, fp.Frames (g s)) (s : State) (h : ExecW sX s)
    (hCL : ArchFacts.CfgAtControlLocal) : ExecW sX { s with regs := g s s.regs } := by
  obtain ⟨hR, hEF, hK, hT, hI⟩ := hB
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨hES.cycleExecReady_frames_value fp (g s) (fr s) s hR.1
      (hR.2 s s.regs ((cycleExecReady_iff s).1 h1).1.btt) h1,
    execFrame_frames_disjoint fp (g s) (fr s) hEF s.regs h2,
    kmc_of_agree (hES.agree_of_disjoint (fr s) hK s.regs) h3, ?_, ?_,
    IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_congr' (e := s) rfl rfl h6⟩
  · have a := hES.agree_of_disjoint (ls := [.field .ShouldAdvanceIT]) (fr s) (by simpa using hI)
      s.regs
    have := congrArg (fun q : Regs => q.ShouldAdvanceIT) (a _ (List.mem_singleton_self _))
    simp only [Loc.copy] at this
    rw [show Register.ShouldAdvanceIT.get (g s s.regs) = Register.ShouldAdvanceIT.get s.regs from
      this.symm]
    exact h4
  · intro va
    rw [← h5 va]
    exact hCL s _ va (hES.agree_of_disjoint (fr s) hT s.regs)

private theorem execW_set_census {sX : State} (g : State → Regs → Regs) (fp : Footprint)
    (hC : (∀ l ∈ fp, l ∈ s3DataLocs) ∨ BranchSetOK g fp) (fr : ∀ s, fp.Frames (g s)) (s : State)
    (h : ExecW sX s) (hCL : ArchFacts.CfgAtControlLocal) :
    ExecW sX { s with regs := g s s.regs } :=
  hC.elim (fun hd => execW_set_data g fp hd fr s h hCL)
    (fun hb => execW_set_branch g fp hb fr s h hCL)

private theorem execInvW_set_census {sX : State} (W : Footprint) (hWd : W.Pairwise Exception.Disj)
    (g : State → Regs → Regs) (fp : Footprint) (hC : CensusSet W g fp)
    (hd : ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ fp, LocAlg.overlap r l = false)
    (fr : ∀ s, fp.Frames (g s)) (s : State) (h : ExecInvW W sX s)
    (hCL : ArchFacts.CfgAtControlLocal) : ExecInvW W sX { s with regs := g s s.regs } :=
  ⟨⟨execW_set_census g fp hC.2 fr s h.1.1 hCL, fun k hk =>
      hES.agreeAt_trans (h.1.2 k hk)
        (hES.agree_of_disjoint (fr s) hd s.regs k hk)⟩,
    hRCM.restore_trans hWd _ _ _ h.2 (hRCM.restore_frame_mono hC.1 (fr s s.regs))⟩

private theorem answers_same {α : Type} {q : SailM α} {s t : State} {v : α}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) (he : t.events = s.events)
    (h : Debug.Answers q s v) : Debug.Answers q t v :=
  fun u hu => h u ⟨hu.1.trans hr, hu.2.1.trans hm, hu.2.2.1.trans ht, hu.2.2.2.trans he⟩

private theorem execW_same_ev {sX s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (ht : t.tags = s.tags) (he : t.events = s.events) (h : ExecW sX s) : ExecW sX t := by
  obtain ⟨hCER, hEF, hKMC, hIT, hCfg, hTI⟩ := h
  obtain ⟨⟨hOff, hUser, hCyc, hBtt⟩, hNS⟩ := (cycleExecReady_iff s).1 hCER
  have hOff' : Debug.Off t :=
    ⟨hr ▸ hOff.mdscr,
     ⟨let ⟨w, ha, h1, h2, h3⟩ := hOff.noHalt.edscr
      ⟨w, answers_same hr hm ht he ha, h1, h2, h3⟩,
      answers_same hr hm ht he hOff.noHalt.edeccr,
      hr ▸ hOff.noHalt.edecr⟩,
     answers_same hr hm ht he hOff.speOff,
     hr ▸ hOff.speIdle,
     hr ▸ answers_same hr hm ht he hOff.brbeOff⟩
  have hUser' : Debug.UserCtx t :=
    ⟨hr ▸ hUser.el0, hr ▸ hUser.aarch64, hr ▸ hUser.noAArch32Above,
     hr ▸ hUser.securityEncoding, hr ▸ hUser.aa64el0, hr ▸ hUser.pmuCounters⟩
  have hCER' : CycleExecReady t :=
    (cycleExecReady_iff t).2 ⟨⟨hOff', hUser', hr ▸ hCyc, hr ▸ hBtt⟩, hr ▸ hNS⟩
  exact ⟨hCER', hr ▸ hEF, hr ▸ hKMC, hr ▸ hIT,
    fun va => (hFT.cfgAt_regs_only s t va hr).trans (hCfg va),
    IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_congr' hm ht hTI⟩

private theorem execInvW_same_ev {W : Footprint} {sX s t : State} (hr : t.regs = s.regs)
    (hm : t.mem = s.mem) (ht : t.tags = s.tags) (he : t.events = s.events)
    (h : ExecInvW W sX s) : ExecInvW W sX t :=
  ⟨⟨execW_same_ev hr hm ht he h.1.1, hr ▸ h.1.2⟩, hr ▸ h.2⟩

/-- **Discharges `S3V2Top.Leaves.prog_runOK_execInvTS_sets`** (D882/D903). -/
theorem prog_runOK_execInvTS_sets (hCL : ArchFacts.CfgAtControlLocal) :
    S3V2F.prog_runOK_execInvTS_sets :=
  fun sX W hWd hCall hCallT hRaise p hQ hW hC hR hCh hF hA s hs =>
  prog_runOK_quietTS_args_sets (Is := ExecInvW W sX) (Iw := ExecW sX)
    (R := Exception.Iesb.entryReadLocs) (P := CensusSet W)
    (fun _ h => h.1.1)
    (fun g fp hP hd fr s hs => execInvW_set_census W hWd g fp hP hd fr s hs hCL)
    (fun g fp hP fr s hs => execW_set_census g fp hP.2 fr s hs hCL)
    (fun _ _ hr hm ht he h => execInvW_same_ev hr hm ht he h)
    (fun _ _ hr hm ht he h => execW_same_ev hr hm ht he h)
    hCall hCallT hRaise p hQ hW hC hR hCh hF _ hA s hs trivial

end IsaWitness.Std.Cycle.Proof.S3V2
end
