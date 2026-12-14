/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.EarlyEnd
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.Cycle.Proof.S3V2.MemArgs
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.Internal.Receipt.Transport
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Translate
open IsaWitness.Std.Cycle.Proof.S3CensusFpCore

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem execInvW_of_sameRegs_takenInv'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    {W : Footprint} {sX u t : State} (hI : ExecInvW W sX u)
    (hr : t.regs = u.regs) (hTI : TakenInv sX t) : ExecInvW W sX t := by
  refine ⟨⟨⟨hDA.cycleExecReady_sameRegs hr hI.1.1.1, hr.symm ▸ hI.1.1.2.1,
    hr.symm ▸ hI.1.1.2.2.1, hr.symm ▸ hI.1.1.2.2.2.1, ?_, hTI⟩,
    hr.symm ▸ hI.1.2⟩, hr.symm ▸ hI.2⟩
  intro va
  have hcfg : Translate.cfgAt t va = Translate.cfgAt u va := by
    cases hu : Translate.cfgAt u va with
    | none =>
      cases ht : Translate.cfgAt t va with
      | none => rfl
      | some c =>
        have := hFT.cfgAt_some_of_regs ht hr.symm
        rw [hu] at this; cases this
    | some c => exact hFT.cfgAt_some_of_regs hu hr
  exact hcfg.trans (hI.1.1.2.2.2.2.1 va)

private theorem entryFootprint_split' (el : BitVec 2) (Y : Footprint) :
    entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ Y)) =
      entryFp el ++ Y := by
  unfold entryFp entryFootprint
  simp only [List.append_assoc]

private theorem restore_compose_dedup'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (X : Footprint) (el : BitVec 2) (hX : X.Pairwise Disj) (hXn : X.Nodup)
    (hdisj : (entryFp el ++ dedupFp el X).Pairwise Disj)
    (hnodup : (entryFp el ++ dedupFp el X).Nodup)
    (s e t : Regs) (h1 : X.restore s e = s) (h2 : (entryFp el).restore e t = e) :
    (entryFp el ++ X).restore s t = s := by
  have hsub : X ⊆ entryFp el ++ dedupFp el X := by
    intro l hl
    by_cases h : l ∈ entryFp el
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨hl, by simpa using h⟩)
  have hse := hRM.restore_frame_mono hsub h1
  have het := hRM.restore_frame_mono (B := entryFp el ++ dedupFp el X)
    (List.subset_append_left _ _) h2
  have hL := hRM.restore_trans hdisj s e t hse het
  have hApp : ∀ (A B : Footprint) (a r : Regs),
      (A ++ B).restore a r = B.restore a (A.restore a r) :=
    fun A B a r => List.foldl_append
  rw [hApp] at hL ⊢
  have hp : X.Perm (dedupFp el X ++ X.filter (fun l => !decide (l ∉ entryFp el))) :=
    (List.filter_append_perm _ X).symm
  rw [hRC.restore_perm hp hX, hApp, hL, hRA.restore_self]

private theorem procState_ext_wv (p q : ProcState)
    (hn : p.N = q.N ∧ p.Z = q.Z ∧ p.C = q.C ∧ p.V = q.V)
    (h : ∀ f : PField, f.get p = f.get q) : p = q := by
  have kD := h .D; have kA := h .A; have kI := h .I; have kF := h .F; have kEX := h .EXLOCK
  have kPAN := h .PAN; have kUAO := h .UAO; have kDIT := h .DIT; have kTCO := h .TCO
  have kPM := h .PM; have kPP := h .PPEND; have kBT := h .BTYPE; have kZA := h .ZA
  have kSM := h .SM; have kAI := h .ALLINT; have kSS := h .SS; have kIL := h .IL
  have kEL := h .EL; have kRW := h .nRW; have kSP := h .SP; have kQ := h .Q
  have kGE := h .GE; have kSSBS := h .SSBS; have kIT := h .IT; have kJ := h .J
  have kT := h .T; have kE := h .E; have kM := h .M
  obtain ⟨hN, hZ, hC, hV⟩ := hn
  cases p; cases q
  simp only [PField.get] at *
  subst_vars; rfl

private theorem pstate_of_agree' {a b : Regs} (h : Agree entryReadLocs a b) :
    a.PSTATE = b.PSTATE := by
  have hn := congrArg (fun r : Regs => r.PSTATE) (h .nzcv (by decide))
  simp only [Loc.copy] at hn
  refine procState_ext_wv _ _
    ⟨by simpa using congrArg ProcState.N hn, by simpa using congrArg ProcState.Z hn,
     by simpa using congrArg ProcState.C hn, by simpa using congrArg ProcState.V hn⟩ (fun f => ?_)
  have hf := congrArg (fun r : Regs => f.get r.PSTATE) (h (.pstate f) (by cases f <;> decide))
  cases f <;> simpa only [Loc.copy, PField.get, PField.set] using hf

private theorem takenMem_of_inv' {s e : State} (h : TakenInv s e) : TakenMem s e := by
  refine ⟨h.1, fun a ha => ?_⟩
  rcases h.2.1 a ha with h1 | ⟨va, c, acc, hcfg, d, hd, hle, hlt⟩
  · exact .inl h1
  · exact .inr ⟨va, c, acc, hcfg, d, hd, hle, hlt, (h.2.2.1 va c acc hcfg d hd).1⟩

private theorem takenMem_congr' {s e t : State} (hm : t.mem = e.mem) (ht : t.tags = e.tags)
    (h : TakenMem s e) : TakenMem s t := by
  unfold TakenMem Translate.memOf at h ⊢
  rw [hm, ht]
  exact h

private theorem edscrOk_of_kmc_wv {r : Regs} (kernel : KernelMaintainedCfg r) :
    (Register._EDSCR.get r).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  rcases kernel.edscrNonDebug with h | h <;> simp only [Atom.holds, beq_iff_eq] at h
  · show (r.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h]; decide
  · show (r.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h]; decide

theorem excTakenDone_of_dataAbort'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    {W : Footprint} (hW : WriteFpOK W) {sX u before : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (va : BitVec 64) (fault : FaultRecord)
    (hregs : before.regs = u.regs) (hTI : TakenInv sX before)
    (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false) :
    ∃ tE, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExcTakenDone W sX tE := by
  have hNotT16 : u.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hI.1.1.2.1.2]; intro h; cases h
  obtain ⟨el, rec, entry, tE, hLv, hTy, hrE, hmE, htE, hCtx, hQ, hTake, hAb, hEL, hRec,
    hIT, hEnc, hSpe, hSS⟩ :=
    hDA.dataAbort_take u before va fault hI.1.1.1 hI.1.1.2.1.1.1 hI.1.1.2.1.1.2.1
      hI.1.1.2.1.1.2.2 hNotT16 hregs shape data
  have hne : el ≠ 0#2 := by rcases hLv with rfl | rfl <;> decide
  have hRecS : ReceiptMem TakenMem { entrySub with spe := entrySub.spe ++ W }
      el rec before.regs._PC 0 sX tE := by
    obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hRec
    have hview : Agree entryReadLocs sX.regs entry.regs := hrE.symm ▸ hI.1.2
    have hP : entry.regs.PSTATE = sX.regs.PSTATE := (pstate_of_agree' hview).symm
    have hmemE : TakenMem sX entry :=
      takenMem_of_inv' (takenInv_congr' hmE htE hTI)
    obtain ⟨hWd, hWx, hWn⟩ := hW
    obtain ⟨hd, hn⟩ := hWd el hLv
    refine ⟨q, d, hRT.reads_transport_agree q el rec 0 hne sX entry ha64 hview hR,
      h1, h2, by rw [h3, hP], h4, h5, ?_, takenMem_congr' h7 h8 hmemE⟩
    show (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ W))).restore
      sX.regs tE.regs = sX.regs
    rw [entryFootprint_split']
    exact restore_compose_dedup' W el hWx hWn hd hn sX.regs entry.regs tE.regs
      (hrE.symm ▸ hI.2) h6
  have hfar : reportsFar rec.exceptype = true →
      tE.regs.bank_BitVec_64 (Cycle.farOf el) = rec.vaddress := by
    intro _
    have hf := (hRT.s6_exceptionEntry_far el hLv rec before.regs._PC 0 entry hCtx hQ _ tE hTake).1
      (by rw [reports, hTy]; rfl) (by rw [hTy]; rfl)
    rcases hLv with rfl | rfl <;> exact hf
  have hOut : ExceptionOutcomeTaken W .dataAbort sX tE :=
    ⟨el, rec, before.regs._PC, 0, hLv.elim .inl (fun h => .inr (.inl h)),
      by rw [hTy]; rfl, hEL, hRecS, hfar⟩
  have hEd : EdscrOk tE := by
    have he := hRT.takeException_preserves_edscr el hLv rec (.inr (.inr hTy))
      before.regs._PC 0 entry tE hCtx hQ hTake
    unfold EdscrOk; rw [he, hrE]; exact edscrOk_of_kmc_wv hI.1.1.2.2.1
  have hITt : Register.ShouldAdvanceIT.get tE.regs = false := hIT.trans hI.1.1.2.2.2.1
  have hEncT : tE.regs.«__ThisInstrEnc» = .__A64 := hEnc.trans hI.1.1.2.1.2
  obtain ⟨t, hSEnd, hEdSync⟩ := hSE.syncEnd_of_epilogueReady tE hSpe hSS hITt (.inl hEncT)
  exact ⟨tE, hAb, .dataAbort, hOut, t, hSEnd, by unfold EdscrOk at hEd ⊢; rwa [hEdSync]⟩

theorem excTakenDone_of_alignmentAbort'
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [hRC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [hRM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    {W : Footprint} (hW : WriteFpOK W) {sX u before : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (va : BitVec 64) (acc : AccessDescriptor)
    (hregs : before.regs = u.regs) (hTI : TakenInv sX before)
    (noLs64 : acc.ls64 = false)
    (data : (acc.acctype == .AccessType_IFETCH) = false) :
    ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort va f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExcTakenDone W sX tE := by
  have hNotT16 : u.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hI.1.1.2.1.2]; intro h; cases h
  obtain ⟨el, rec, entry, tE, hLv, hTy, hrE, hmE, htE, hCtx, hQ, hTake, hAb, hEL, hRec,
    hIT, hEnc, hSpe, hSS⟩ :=
    hDA.alignmentAbort_take u before va acc hI.1.1.1 hI.1.1.2.1.1.1 hI.1.1.2.1.1.2.1
      hI.1.1.2.1.1.2.2 hNotT16 hregs noLs64 data
  have hne : el ≠ 0#2 := by rcases hLv with rfl | rfl <;> decide
  have hRecS : ReceiptMem TakenMem { entrySub with spe := entrySub.spe ++ W }
      el rec before.regs._PC 0 sX tE := by
    obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hRec
    have hview : Agree entryReadLocs sX.regs entry.regs := hrE.symm ▸ hI.1.2
    have hP : entry.regs.PSTATE = sX.regs.PSTATE := (pstate_of_agree' hview).symm
    have hmemE : TakenMem sX entry :=
      takenMem_of_inv' (takenInv_congr' hmE htE hTI)
    obtain ⟨hWd, hWx, hWn⟩ := hW
    obtain ⟨hd, hn⟩ := hWd el hLv
    refine ⟨q, d, hRT.reads_transport_agree q el rec 0 hne sX entry ha64 hview hR,
      h1, h2, by rw [h3, hP], h4, h5, ?_, takenMem_congr' h7 h8 hmemE⟩
    show (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ W))).restore
      sX.regs tE.regs = sX.regs
    rw [entryFootprint_split']
    exact restore_compose_dedup' W el hWx hWn hd hn sX.regs entry.regs tE.regs
      (hrE.symm ▸ hI.2) h6
  have hfar : reportsFar rec.exceptype = true →
      tE.regs.bank_BitVec_64 (Cycle.farOf el) = rec.vaddress := by
    intro _
    have hf := (hRT.s6_exceptionEntry_far el hLv rec before.regs._PC 0 entry hCtx hQ _ tE hTake).1
      (by rw [reports, hTy]; rfl) (by rw [hTy]; rfl)
    rcases hLv with rfl | rfl <;> exact hf
  have hOut : ExceptionOutcomeTaken W .dataAbort sX tE :=
    ⟨el, rec, before.regs._PC, 0, hLv.elim .inl (fun h => .inr (.inl h)),
      by rw [hTy]; rfl, hEL, hRecS, hfar⟩
  have hEd : EdscrOk tE := by
    have he := hRT.takeException_preserves_edscr el hLv rec (.inr (.inr hTy))
      before.regs._PC 0 entry tE hCtx hQ hTake
    unfold EdscrOk; rw [he, hrE]; exact edscrOk_of_kmc_wv hI.1.1.2.2.1
  have hITt : Register.ShouldAdvanceIT.get tE.regs = false := hIT.trans hI.1.1.2.2.2.1
  have hEncT : tE.regs.«__ThisInstrEnc» = .__A64 := hEnc.trans hI.1.1.2.1.2
  obtain ⟨t, hSEnd, hEdSync⟩ := hSE.syncEnd_of_epilogueReady tE hSpe hSS hITt (.inl hEncT)
  exact ⟨tE, hAb, .dataAbort, hOut, t, hSEnd, by unfold EdscrOk at hEd ⊢; rwa [hEdSync]⟩

end IsaWitness.Std.Cycle.Proof.S3V2Surge
