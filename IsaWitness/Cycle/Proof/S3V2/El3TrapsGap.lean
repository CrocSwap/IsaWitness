/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace IsaWitness.Cycle.Proof.S3V2.El3TrapsGap
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame

private theorem copy_eq_of_restore_disj {l : Loc} {W : Footprint}
    (hd : ∀ l' ∈ W, UserView.LocAlg.overlap l l' = false) {a b : Regs}
    (h : W.restore a b = a) : l.copy b a = a := by
  have hcomm := UserView.LocAlg.copy_restore_comm hd b a b
  rw [h, UserView.LocAlg.copy_self] at hcomm
  exact hcomm.trans h

private theorem entryFp3_disj_field (l : Loc)
    (hl : l ∈ [Loc.field .ShouldAdvanceIT, .field .__ThisInstrEnc,
      .bBool .SPESampleInFlight, .field .FeatureImpl, .bBitVec_64 .SCR_EL3,
      .bBitVec_64 .MDSCR_EL1]) :
    ∀ k ∈ entryFootprint 3#2 (entrySub.sve ++ entrySub.brbe ++ entrySub.spe),
      UserView.LocAlg.overlap l k = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem procState_ext' (p q : ProcState)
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
  subst_vars
  rfl

private theorem pstate_of_agree {a b : Regs} (h : Agree entryReadLocs a b) :
    a.PSTATE = b.PSTATE := by
  have hn := congrArg (fun r : Regs => r.PSTATE) (h .nzcv (by unfold entryReadLocs; decide))
  simp only [Loc.copy] at hn
  refine procState_ext' a.PSTATE b.PSTATE
    ⟨by simpa using congrArg ProcState.N hn, by simpa using congrArg ProcState.Z hn,
     by simpa using congrArg ProcState.C hn, by simpa using congrArg ProcState.V hn⟩ (fun f => ?_)
  have hf : Loc.pstate f ∈ entryReadLocs := by cases f <;> (unfold entryReadLocs; decide)
  have he := congrArg (fun r : Regs => f.get r.PSTATE) (h (.pstate f) hf)
  cases f <;> simpa [Loc.copy, PField.get, PField.set] using he

private theorem entryFootprint_split (el : BitVec 2) (X : Footprint) :
    entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X)) =
      S3CensusFpCore.entryFp el ++ X := by
  unfold S3CensusFpCore.entryFp entryFootprint
  simp only [List.append_assoc]

private theorem takenMem_of_inv {s e : State} (h : Cycle.TakenInv s e) : Cycle.TakenMem s e := by
  obtain ⟨htag, hloc, hflag, _⟩ := h
  refine ⟨htag, fun a ha => ?_⟩
  rcases hloc a ha with hW | ⟨va, c, acc, hcfg, d, hd, hlo, hhi⟩
  · exact Or.inl hW
  · exact Or.inr ⟨va, c, acc, hcfg, d, hd, hlo, hhi, (hflag va c acc hcfg d hd).1⟩

private theorem takenMem_congr {s e t : State} (hm : t.mem = e.mem) (ht : t.tags = e.tags)
    (h : Cycle.TakenMem s e) : Cycle.TakenMem s t := by
  have hmo : Translate.memOf t = Translate.memOf e := by unfold Translate.memOf; rw [hm]
  obtain ⟨htag, hloc⟩ := h
  refine ⟨ht.trans htag, fun a ha => ?_⟩
  rcases hloc a (hm ▸ ha) with hW | ⟨va, c, acc, hcfg, d, hd, hlo, hhi, hfl⟩
  · exact Or.inl hW
  · exact Or.inr ⟨va, c, acc, hcfg, d, hd, hlo, hhi, hmo ▸ hfl⟩

private theorem receipt_transport_dedup [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    (X : Footprint) (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (hel : el ≠ 0#2) (s e t : State) (hX : X.Pairwise Disj) (hXn : X.Nodup)
    (hdisj : (S3CensusFpCore.entryFp el ++ S3CensusFpCore.dedupFp el X).Pairwise Disj)
    (hnodup : (S3CensusFpCore.entryFp el ++ S3CensusFpCore.dedupFp el X).Nodup)
    (ha64 : s.regs.PSTATE.nRW = 0#1) (hview : Agree entryReadLocs s.regs e.regs)
    (hregs : X.restore s.regs e.regs = s.regs) (hmem : Cycle.TakenMem s e)
    (h : Receipt entrySub el rec ret off e t) :
    ReceiptMem Cycle.TakenMem { entrySub with spe := entrySub.spe ++ X } el rec ret off s t := by
  obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hP : e.regs.PSTATE = s.regs.PSTATE := (pstate_of_agree hview).symm
  unfold ReceiptMem
  refine ⟨q, d, hEl3.reads_transport_agree q el rec off hel s e ha64 hview hR,
    h1, h2, ?_, h4, h5, ?_, takenMem_congr h7 h8 hmem⟩
  · rw [h3, hP]
  · show (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))).restore
      s.regs t.regs = s.regs
    rw [entryFootprint_split]
    exact hEl3.restore_compose_dedup X el hX hXn hdisj hnodup s.regs e.regs t.regs hregs h6

private theorem excTakenDone_of_receipt3
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {W : Footprint} {sX u tE : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u)
    (hX : W.Pairwise Disj) (hXn : W.Nodup)
    (hFp : (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Pairwise Disj ∧
      (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Nodup)
    {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (hNoFar : IsaWitness.Std.Exception.reportsFar rec.exceptype = false)
    (hRec : Receipt entrySub 3#2 rec ret off u tE)
    (hEdscr : Register._EDSCR.get tE.regs = Register._EDSCR.get u.regs) :
    ExcTakenDone W sX tE := by
  obtain ⟨⟨hEW, hAgree⟩, hres⟩ := h
  obtain ⟨hCER, ⟨_, a64enc⟩, kernel, hIT, _, hTI⟩ := hEW
  obtain ⟨hd, hn⟩ := hFp
  have hEL : tE.regs.PSTATE.EL = 3#2 := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hRec
    simp only [hps, IsaWitness.Std.Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hRestore : (entryFootprint 3#2 (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).restore
      u.regs tE.regs = u.regs := by
    obtain ⟨_, _, _, _, _, _, _, _, h6, _, _⟩ := hRec
    exact h6
  have hNoIT : Register.ShouldAdvanceIT.get tE.regs = false := by
    have hc := copy_eq_of_restore_disj (entryFp3_disj_field (.field .ShouldAdvanceIT) (by simp))
      hRestore
    have hf : tE.regs.ShouldAdvanceIT = u.regs.ShouldAdvanceIT := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.ShouldAdvanceIT) hc
    change tE.regs.ShouldAdvanceIT = false
    rw [hf]; exact hIT
  have hA64 : Register.__ThisInstrEnc.get tE.regs = .__A64 := by
    have hc := copy_eq_of_restore_disj (entryFp3_disj_field (.field .__ThisInstrEnc) (by simp))
      hRestore
    have hf : tE.regs.__ThisInstrEnc = u.regs.__ThisInstrEnc := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.__ThisInstrEnc) hc
    change tE.regs.__ThisInstrEnc = .__A64
    rw [hf]; exact a64enc
  have hSpe : Register.SPESampleInFlight.get tE.regs = false := by
    have hc := copy_eq_of_restore_disj (entryFp3_disj_field (.bBool .SPESampleInFlight) (by simp))
      hRestore
    have hf : tE.regs.bank_Bool .SPESampleInFlight = u.regs.bank_Bool .SPESampleInFlight := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.bank_Bool .SPESampleInFlight) hc
    change tE.regs.bank_Bool .SPESampleInFlight = false
    rw [hf]; exact ((cycleExecReady_iff u).1 hCER).1.off.speIdle
  have hFeat : tE.regs.FeatureImpl = u.regs.FeatureImpl := by
    have hc := copy_eq_of_restore_disj (entryFp3_disj_field (.field .FeatureImpl) (by simp))
      hRestore
    simpa [Loc.copy] using congrArg (fun r : Regs => r.FeatureImpl) hc
  have hScr : Register.SCR_EL3.get tE.regs = Register.SCR_EL3.get u.regs := by
    have hc := copy_eq_of_restore_disj (entryFp3_disj_field (.bBitVec_64 .SCR_EL3) (by simp))
      hRestore
    simpa [Loc.copy, Register.SCR_EL3] using
      congrArg (fun r : Regs => r.bank_BitVec_64 .SCR_EL3) hc
  have hMdscr : Register.MDSCR_EL1.get tE.regs = Register.MDSCR_EL1.get u.regs := by
    have hc := copy_eq_of_restore_disj (entryFp3_disj_field (.bBitVec_64 .MDSCR_EL1) (by simp))
      hRestore
    simpa [Loc.copy, Register.MDSCR_EL1] using
      congrArg (fun r : Regs => r.bank_BitVec_64 .MDSCR_EL1) hc
  have hReady := (cycleExecReady_iff u).1 hCER
  have hEndRoute : tE.regs.ShouldAdvanceSS = true → CycleEndRouting tE := by
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [featureAt, hFeat]; exact hReady.2.1
    · simp only [Regime.haveEL, featureAt, hFeat]; exact hReady.2.2.1
    · rw [hScr]; exact hReady.2.2.2
    · simp only [Regime.noAArch32Above, featureAt, hFeat]; exact hReady.1.user.noAArch32Above
    · simp only [featureAt, hFeat]; exact hReady.1.user.aa64el0
    · intro h2; rw [hEL] at h2; exact absurd h2 (by decide)
    · rw [hMdscr]; exact hReady.1.off.mdscr.1
  obtain ⟨t, hSyncEnd, hEdT⟩ := hSE.syncEnd_of_epilogueReady tE hSpe hEndRoute hNoIT (Or.inl hA64)
  have hEdU : EdscrOk u := by
    unfold EdscrOk
    rcases kernel.edscrNonDebug with h1 | h1 <;> simp only [Atom.holds, beq_iff_eq] at h1
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
  have hEdFinal : EdscrOk t := by
    unfold EdscrOk at hEdU ⊢
    rw [hEdT, hEdscr]
    exact hEdU
  refine ⟨Cycle.ExceptionClass.ofException rec.exceptype, ?_, t, hSyncEnd, hEdFinal⟩
  refine ⟨3#2, rec, ret, off, Or.inr (Or.inr rfl), rfl, hEL, ?_,
    fun hf => by rw [hNoFar] at hf; cases hf⟩
  exact receipt_transport_dedup W 3#2 rec ret off (by decide) sX u tE hX hXn hd hn ha64
    hAgree hres (takenMem_of_inv hTI) hRec

private theorem e3_sub :
    ∀ a ∈ entryFootprint 3#2 (entrySub.sve ++ entrySub.brbe ++ entrySub.spe),
      a ∈ entryFootprint 1#2 (entrySub.sve ++ entrySub.brbe ++ entrySub.spe) ∨
        a ∈ [Loc.bBitVec_64 .ELR_EL3, .bBitVec_64 .SPSR_EL3,
          .bBitVec_64 .ESR_EL3, .bBitVec_64 .FAR_EL3] := by
  decide +kernel

private theorem e3_own :
    (entryFootprint 3#2 (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).Pairwise Disj ∧
    (entryFootprint 3#2 (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).Nodup := by
  unfold IsaWitness.Std.Exception.Disj; exact ⟨by decide +kernel, by decide +kernel⟩

private theorem four_disj :
    ∀ a ∈ [Loc.bBitVec_64 .ELR_EL3, .bBitVec_64 .SPSR_EL3,
        .bBitVec_64 .ESR_EL3, .bBitVec_64 .FAR_EL3],
      ∀ b ∈ Cycle.takenLocs ++ CycleAmbient.tail ++
          [Loc.bBool .«__ExclusiveMonitorSet», .field .RC, .bInt .SEE],
        Disj a b ∧ a ≠ b := by
  unfold IsaWitness.Std.Exception.Disj; decide +kernel

private theorem mem_gapFp {ws : List Loc} {cs : List CallKind}
    (hws : ∀ l ∈ ws, l ∈ Cycle.takenLocs) {b : Loc}
    (hb : b ∈ execWritesFp (ws ++ callWrites cs)) :
    b ∈ Cycle.takenLocs ++ CycleAmbient.tail ++
      [Loc.bBool .«__ExclusiveMonitorSet», .field .RC, .bInt .SEE] := by
  unfold execWritesFp at hb
  rcases List.mem_insert_iff.1 hb with rfl | hb
  · simp
  rcases List.mem_append.1 hb with hb | hb
  · exact List.mem_append_left _ (List.mem_append_left _ (hws b hb))
  · unfold callWrites at hb
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hb)
    cases k <;> simp_all [callKindWrites]
    all_goals (rcases hk with rfl | rfl | rfl | rfl <;> decide +kernel)

private theorem gap_e1_e3 :
    ∀ b ∈ Cycle.takenLocs ++ CycleAmbient.tail ++
        [Loc.bBool .«__ExclusiveMonitorSet», .field .RC, .bInt .SEE],
      b ∈ S3CensusFpCore.entryFp 1#2 → b ∈ S3CensusFpCore.entryFp 3#2 := by
  decide +kernel

private theorem writeFpOK3_of_gapFp {W : Footprint}
    (hF : ∃ (ws : List Loc) (cs : List CallKind),
      W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ Cycle.takenLocs)
    (hW : WriteFpOK W) :
    (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Pairwise Disj ∧
    (S3CensusFpCore.entryFp 3#2 ++ S3CensusFpCore.dedupFp 3#2 W).Nodup := by
  obtain ⟨hWd, hWx, hWn⟩ := hW
  obtain ⟨ws, cs, rfl, hws⟩ := hF
  have h1 := hWd 1#2 (by decide)
  obtain ⟨_, _, pX⟩ := List.pairwise_append.1 h1.1
  have nX := (List.nodup_append.1 h1.2).2.2
  have cross : ∀ a ∈ S3CensusFpCore.entryFp 3#2,
      ∀ b ∈ S3CensusFpCore.dedupFp 3#2 (execWritesFp (ws ++ callWrites cs)),
        Disj a b ∧ a ≠ b := by
    intro a ha b hb
    obtain ⟨hbW, hb3⟩ := List.mem_filter.1 hb
    have hb3' : b ∉ S3CensusFpCore.entryFp 3#2 := by simpa using hb3
    have hb1 : b ∈ S3CensusFpCore.dedupFp 1#2 (execWritesFp (ws ++ callWrites cs)) :=
      List.mem_filter.2 ⟨hbW, by simpa using fun h => hb3' (gap_e1_e3 b (mem_gapFp hws hbW) h)⟩
    rcases e3_sub a ha with h | h
    · exact ⟨pX a h b hb1, nX a h b hb1⟩
    · exact four_disj a h b (mem_gapFp hws hbW)
  exact ⟨List.pairwise_append.2 ⟨e3_own.1, hWx.filter _, fun a ha b hb => (cross a ha b hb).1⟩,
    List.nodup_append.2 ⟨e3_own.2, hWn.filter _, fun a ha b hb => (cross a ha b hb).2⟩⟩

/-- D899: discharges `S3V2Top.Leaves.el3Traps_of_gapFp` (C9-clean). -/
theorem el3Traps_of_gapFp_proved
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts] :
    S3V2F.el3Traps_of_gapFp := by
  intro W sX u e hF hW _hD ha64 hI h
  have hW3 := writeFpOK3_of_gapFp hF hW
  have hEW := hI.1.1
  have hReady := (cycleExecReady_iff u).1 hEW.1
  have hSync := hEW.2.1.1
  have hEnc : u.regs.__ThisInstrEnc ≠ .__T16 := by
    have hA64 : u.regs.__ThisInstrEnc = .__A64 := hEW.2.1.2
    rw [hA64]; intro h; cases h
  have h3 : Regime.haveEL u.regs 3#2 = true := hReady.2.2.1
  change RunOK2 _ _ _ (Exc.run e u)
  rcases h with h | h
  · cases e with
    | fpAccessTrap el =>
      obtain ⟨rfl, _⟩ := h
      obtain ⟨rec, ret, off, t, hT, hRec, hNoFar, hEd⟩ := hEl3.el3_fpAccessTrap_taken u
        hReady.1.user hReady.1.off hSync.1 hSync.2.1 hReady.2.1 hEnc h3
      change RunOK2 _ _ _ (AArch64_AdvSIMDFPAccessTrap 3#2 u)
      rw [hT]
      exact ⟨by simp [AllowedExc, IsExceptionTaken],
        by simpa [IsExceptionTaken] using
          excTakenDone_of_receipt3 ha64 hI hW.2.1 hW.2.2 hW3 hNoFar hRec hEd⟩
    | takeException el rec ret off =>
      obtain ⟨rfl, _, hKindL, hNoPa, hRepFar, _⟩ := h
      obtain ⟨t, hT, hRec, hEd⟩ := hEl3.el3_takeException_taken rec ret off u
        hReady.1.user hReady.1.off hSync.1 hSync.2.1 hReady.2.1 hEnc h3 hKindL hNoPa
      change RunOK2 _ _ _ (AArch64_TakeException 3#2 rec ret off u)
      rw [hT]
      exact ⟨by simp [AllowedExc, IsExceptionTaken],
        by simpa [IsExceptionTaken] using
          excTakenDone_of_receipt3 ha64 hI hW.2.1 hW.2.2 hW3 hRepFar hRec hEd⟩
    | _ => exact h.elim
  · cases e with
    | systemAccessTrap el ec =>
      obtain ⟨rfl, rfl, _⟩ := h
      obtain ⟨rec, ret, off, t, hT, hRec, hNoFar, hEd⟩ := hEl3.el3_systemAccessTrap7_taken u
        hReady.1.user hReady.1.off hSync.1 hSync.2.1 hReady.2.1 hEnc h3
      change RunOK2 _ _ _ (AArch64_SystemAccessTrap 3#2 7 u)
      rw [hT]
      exact ⟨by simp [AllowedExc, IsExceptionTaken],
        by simpa [IsExceptionTaken] using
          excTakenDone_of_receipt3 ha64 hI hW.2.1 hW.2.2 hW3 hNoFar hRec hEd⟩
    | takeException el rec ret off =>
      obtain ⟨rfl, _, hKindL, hNoPa, hRepFar, _⟩ := h
      obtain ⟨t, hT, hRec, hEd⟩ := hEl3.el3_takeException_taken rec ret off u
        hReady.1.user hReady.1.off hSync.1 hSync.2.1 hReady.2.1 hEnc h3 hKindL hNoPa
      change RunOK2 _ _ _ (AArch64_TakeException 3#2 rec ret off u)
      rw [hT]
      exact ⟨by simp [AllowedExc, IsExceptionTaken],
        by simpa [IsExceptionTaken] using
          excTakenDone_of_receipt3 ha64 hI hW.2.1 hW.2.2 hW3 hRepFar hRec hEd⟩
    | _ => exact h.elim

end IsaWitness.Cycle.Proof.S3V2.El3TrapsGap
