/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Interface.S6
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

/-!
# S3 V2 `dcByVa_sysLeafOK` (D899)

Discharges `S3V2Top.Leaves.dcByVa_sysLeafOK` from `ModelIface.Step.S3DcVa.Facts`,
`ModelIface.Step.S3SyncEnd.Facts`, `ModelIface.Arch.S3El3Traps.Facts`, and `s6_exceptionEntry_stmt`
with zero `ArmFull` unfolding (C9).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.Std.Kit.Core.ObservationFrame

private theorem stepOK_to_runOK2 {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : StepOK Is Iw E r) : RunOK2 Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t => cases e <;> exact h

private theorem runOK2_to_stepOK {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw E r) : StepOK Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t => cases e <;> exact h

private theorem runOK2_weaken_taken_local {α : Type} {Is Iw E1 E2 : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (hE : ∀ t, E1 t → E2 t) (h : RunOK2 Is Iw E1 r) : RunOK2 Is Iw E2 r := by
  cases r with
  | ok _ _ => exact h
  | error e t =>
    cases e with
    | User eu =>
      unfold RunOK2 at h ⊢
      refine ⟨h.1, ?_⟩
      by_cases ht : IsExceptionTaken eu = true
      · simp only [ht, ↓reduceIte] at h ⊢; exact hE t h.2
      · simp only [ht] at h ⊢; exact h.2
    | _ => exact h

private theorem copy_eq_of_restore_disj {l : Loc} {W : Footprint}
    (hd : ∀ l' ∈ W, UserView.LocAlg.overlap l l' = false) {a b : Regs}
    (h : W.restore a b = a) : l.copy b a = a := by
  have hcomm := UserView.LocAlg.copy_restore_comm hd b a b
  rw [h, UserView.LocAlg.copy_self] at hcomm
  exact hcomm.trans h

private theorem procState_ext' (p q : ProcState)
    (hn : p.N = q.N ∧ p.Z = q.Z ∧ p.C = q.C ∧ p.V = q.V)
    (hf : ∀ f : PField, f.get p = f.get q) : p = q := by
  have hD := hf .D; have hA := hf .A; have hI := hf .I; have hF := hf .F
  have hEX := hf .EXLOCK; have hPAN := hf .PAN; have hUAO := hf .UAO; have hDIT := hf .DIT
  have hTCO := hf .TCO; have hPM := hf .PM; have hPP := hf .PPEND; have hBT := hf .BTYPE
  have hZA := hf .ZA; have hSM := hf .SM; have hALL := hf .ALLINT; have hSS := hf .SS
  have hIL := hf .IL; have hEL := hf .EL; have hNRW := hf .nRW; have hSP := hf .SP
  have hQ := hf .Q; have hGE := hf .GE; have hSSBS := hf .SSBS; have hIT := hf .IT
  have hJ := hf .J; have hT := hf .T; have hE := hf .E; have hM := hf .M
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

private theorem entryFp12_disj_field {el : BitVec 2} (hel : el = 1#2 ∨ el = 2#2) (l : Loc)
    (hl : l ∈ [Loc.field .ShouldAdvanceIT, .field .__ThisInstrEnc,
      .bBool .SPESampleInFlight, .field .FeatureImpl, .bBitVec_64 .SCR_EL3,
      .bBitVec_64 .MDSCR_EL1]) :
    ∀ k ∈ entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe),
      UserView.LocAlg.overlap l k = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hel with rfl | rfl <;>
    (rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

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

theorem excTakenDone_of_receipt12_ret [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {W : Footprint} {sX u before mid tE : State} {el : BitVec 2}
    {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hI : ExecInvW W sX u) (hbr : before.regs = u.regs) (_hbt : before.tags = u.tags)
    (hInvB : Cycle.TakenInv sX before)
    (hmr : mid.regs = before.regs) (hmm : mid.mem = before.mem) (hmt : mid.tags = before.tags)
    (hel : el = 1#2 ∨ el = 2#2)
    (hEL : tE.regs.PSTATE.EL = el)
    (hEl2 : el = EL2 → SimdAccess.el2At u.regs = true)
    (hFar : reportsFar rec.exceptype = true →
      tE.regs.bank_BitVec_64 (Cycle.farOf el) = rec.vaddress)
    (hRec : Receipt entrySub el rec ret off mid tE)
    (hEdscr : tE.regs.bank_BitVec_32 ._EDSCR = before.regs.bank_BitVec_32 ._EDSCR) :
    ExcTakenDone W sX tE := by
  obtain ⟨⟨hEW, hAgree⟩, hres⟩ := hI
  obtain ⟨hCER, ⟨_, a64enc⟩, kernel, hIT, _, _⟩ := hEW
  have hmu : mid.regs = u.regs := hmr.trans hbr
  have hRestore : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).restore
      mid.regs tE.regs = mid.regs := by
    obtain ⟨_, _, _, _, _, _, _, _, h6, _, _⟩ := hRec
    exact h6
  have hRestoreU : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).restore
      u.regs tE.regs = u.regs := by rw [← hmu]; exact hRestore
  have hNoIT : Register.ShouldAdvanceIT.get tE.regs = false := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.field .ShouldAdvanceIT) (by simp)) hRestoreU
    have hf : tE.regs.ShouldAdvanceIT = u.regs.ShouldAdvanceIT := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.ShouldAdvanceIT) hc
    change tE.regs.ShouldAdvanceIT = false
    rw [hf]; exact hIT
  have hA64 : Register.__ThisInstrEnc.get tE.regs = .__A64 := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.field .__ThisInstrEnc) (by simp)) hRestoreU
    have hf : tE.regs.__ThisInstrEnc = u.regs.__ThisInstrEnc := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.__ThisInstrEnc) hc
    change tE.regs.__ThisInstrEnc = .__A64
    rw [hf]; exact a64enc
  have hReady := (cycleExecReady_iff u).1 hCER
  have hSpe : Register.SPESampleInFlight.get tE.regs = false := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.bBool .SPESampleInFlight) (by simp)) hRestoreU
    have hf : tE.regs.bank_Bool .SPESampleInFlight = u.regs.bank_Bool .SPESampleInFlight := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.bank_Bool .SPESampleInFlight) hc
    change tE.regs.bank_Bool .SPESampleInFlight = false
    rw [hf]; exact hReady.1.off.speIdle
  have hFeat : tE.regs.FeatureImpl = u.regs.FeatureImpl := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.field .FeatureImpl) (by simp)) hRestoreU
    simpa [Loc.copy] using congrArg (fun r : Regs => r.FeatureImpl) hc
  have hScr : Register.SCR_EL3.get tE.regs = Register.SCR_EL3.get u.regs := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.bBitVec_64 .SCR_EL3) (by simp)) hRestoreU
    simpa [Loc.copy, Register.SCR_EL3] using
      congrArg (fun r : Regs => r.bank_BitVec_64 .SCR_EL3) hc
  have hMdscr : Register.MDSCR_EL1.get tE.regs = Register.MDSCR_EL1.get u.regs := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.bBitVec_64 .MDSCR_EL1) (by simp)) hRestoreU
    simpa [Loc.copy, Register.MDSCR_EL1] using
      congrArg (fun r : Regs => r.bank_BitVec_64 .MDSCR_EL1) hc
  have hEndRoute : tE.regs.ShouldAdvanceSS = true → CycleEndRouting tE := by
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold featureAt; rw [hFeat]; exact hReady.2.1
    · unfold Regime.haveEL featureAt; rw [hFeat]; exact hReady.2.2.1
    · rw [hScr]; exact hReady.2.2.2
    · unfold Regime.noAArch32Above featureAt; rw [hFeat]; exact hReady.1.user.noAArch32Above
    · unfold featureAt; rw [hFeat]; exact hReady.1.user.aa64el0
    · intro h2
      have hEl2At : SimdAccess.el2At tE.regs = SimdAccess.el2At u.regs := by
        unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
          SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
        simp only [hFeat, Register.SCR_EL3, Regs.ref_BitVec_64] at hScr ⊢
        rw [hScr]
      rw [hEl2At]; exact hEl2 (hEL.symm.trans h2)
    · rw [hMdscr]; exact hReady.1.off.mdscr.1
  obtain ⟨t, hSyncEnd, hEdT⟩ := hSE.syncEnd_of_epilogueReady tE hSpe hEndRoute hNoIT (Or.inl hA64)
  have hEdU : EdscrOk u := by
    unfold EdscrOk
    rcases kernel.edscrNonDebug with h1 | h1 <;> simp only [Atom.holds, beq_iff_eq] at h1
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
  have hEdFinal : EdscrOk t := by
    unfold EdscrOk at hEdU ⊢
    rw [hEdT]
    change (tE.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
    rw [hEdscr, hbr]; exact hEdU
  have hNe0 : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  obtain ⟨hd, hn⟩ := hW.1 el hel
  have hAgreeM : Agree Iesb.entryReadLocs sX.regs mid.regs := by rw [hmu]; exact hAgree
  have hResM : W.restore sX.regs mid.regs = sX.regs := by rw [hmu]; exact hres
  have hTMem : Cycle.TakenMem sX mid := takenMem_congr hmm hmt (takenMem_of_inv hInvB)
  refine ⟨Cycle.ExceptionClass.ofException rec.exceptype, ?_, t, hSyncEnd, hEdFinal⟩
  refine ⟨el, rec, ret, off, hel.elim Or.inl (fun h2 => Or.inr (Or.inl h2)), rfl, hEL,
    ?_, hFar⟩
  exact receipt_transport_dedup W el rec ret off hNe0 sX mid tE hW.2.1 hW.2.2 hd hn
    ha64 hAgreeM hResM hTMem hRec

/-- D899: discharges `S3V2Top.Leaves.dcByVa_sysLeafOK`. -/
theorem excTakenDone_of_receipt12 [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {W : Footprint} {sX u before mid tE : State} {el : BitVec 2}
    {rec : ExceptionRecord} {off : Int}
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hI : ExecInvW W sX u) (hbr : before.regs = u.regs) (_hbt : before.tags = u.tags)
    (hInvB : Cycle.TakenInv sX before)
    (hmr : mid.regs = before.regs) (hmm : mid.mem = before.mem) (hmt : mid.tags = before.tags)
    (hel : el = 1#2 ∨ el = 2#2)
    (hEL : tE.regs.PSTATE.EL = el)
    (hEl2 : el = EL2 → SimdAccess.el2At u.regs = true)
    (hFar : reportsFar rec.exceptype = true →
      tE.regs.bank_BitVec_64 (Cycle.farOf el) = rec.vaddress)
    (hRec : Receipt entrySub el rec before.regs._PC off mid tE)
    (hEdscr : tE.regs.bank_BitVec_32 ._EDSCR = before.regs.bank_BitVec_32 ._EDSCR) :
    ExcTakenDone W sX tE := by
  obtain ⟨⟨hEW, hAgree⟩, hres⟩ := hI
  obtain ⟨hCER, ⟨_, a64enc⟩, kernel, hIT, _, _⟩ := hEW
  have hmu : mid.regs = u.regs := hmr.trans hbr
  have hRestore : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).restore
      mid.regs tE.regs = mid.regs := by
    obtain ⟨_, _, _, _, _, _, _, _, h6, _, _⟩ := hRec
    exact h6
  have hRestoreU : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).restore
      u.regs tE.regs = u.regs := by rw [← hmu]; exact hRestore
  have hNoIT : Register.ShouldAdvanceIT.get tE.regs = false := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.field .ShouldAdvanceIT) (by simp)) hRestoreU
    have hf : tE.regs.ShouldAdvanceIT = u.regs.ShouldAdvanceIT := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.ShouldAdvanceIT) hc
    change tE.regs.ShouldAdvanceIT = false
    rw [hf]; exact hIT
  have hA64 : Register.__ThisInstrEnc.get tE.regs = .__A64 := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.field .__ThisInstrEnc) (by simp)) hRestoreU
    have hf : tE.regs.__ThisInstrEnc = u.regs.__ThisInstrEnc := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.__ThisInstrEnc) hc
    change tE.regs.__ThisInstrEnc = .__A64
    rw [hf]; exact a64enc
  have hReady := (cycleExecReady_iff u).1 hCER
  have hSpe : Register.SPESampleInFlight.get tE.regs = false := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.bBool .SPESampleInFlight) (by simp)) hRestoreU
    have hf : tE.regs.bank_Bool .SPESampleInFlight = u.regs.bank_Bool .SPESampleInFlight := by
      simpa [Loc.copy] using congrArg (fun r : Regs => r.bank_Bool .SPESampleInFlight) hc
    change tE.regs.bank_Bool .SPESampleInFlight = false
    rw [hf]; exact hReady.1.off.speIdle
  have hFeat : tE.regs.FeatureImpl = u.regs.FeatureImpl := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.field .FeatureImpl) (by simp)) hRestoreU
    simpa [Loc.copy] using congrArg (fun r : Regs => r.FeatureImpl) hc
  have hScr : Register.SCR_EL3.get tE.regs = Register.SCR_EL3.get u.regs := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.bBitVec_64 .SCR_EL3) (by simp)) hRestoreU
    simpa [Loc.copy, Register.SCR_EL3] using
      congrArg (fun r : Regs => r.bank_BitVec_64 .SCR_EL3) hc
  have hMdscr : Register.MDSCR_EL1.get tE.regs = Register.MDSCR_EL1.get u.regs := by
    have hc := copy_eq_of_restore_disj
      (entryFp12_disj_field hel (.bBitVec_64 .MDSCR_EL1) (by simp)) hRestoreU
    simpa [Loc.copy, Register.MDSCR_EL1] using
      congrArg (fun r : Regs => r.bank_BitVec_64 .MDSCR_EL1) hc
  have hEndRoute : tE.regs.ShouldAdvanceSS = true → CycleEndRouting tE := by
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold featureAt; rw [hFeat]; exact hReady.2.1
    · unfold Regime.haveEL featureAt; rw [hFeat]; exact hReady.2.2.1
    · rw [hScr]; exact hReady.2.2.2
    · unfold Regime.noAArch32Above featureAt; rw [hFeat]; exact hReady.1.user.noAArch32Above
    · unfold featureAt; rw [hFeat]; exact hReady.1.user.aa64el0
    · intro h2
      have hEl2At : SimdAccess.el2At tE.regs = SimdAccess.el2At u.regs := by
        unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
          SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
        simp only [hFeat, Register.SCR_EL3, Regs.ref_BitVec_64] at hScr ⊢
        rw [hScr]
      rw [hEl2At]; exact hEl2 (hEL.symm.trans h2)
    · rw [hMdscr]; exact hReady.1.off.mdscr.1
  obtain ⟨t, hSyncEnd, hEdT⟩ := hSE.syncEnd_of_epilogueReady tE hSpe hEndRoute hNoIT (Or.inl hA64)
  have hEdU : EdscrOk u := by
    unfold EdscrOk
    rcases kernel.edscrNonDebug with h1 | h1 <;> simp only [Atom.holds, beq_iff_eq] at h1
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
  have hEdFinal : EdscrOk t := by
    unfold EdscrOk at hEdU ⊢
    rw [hEdT]
    change (tE.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
    rw [hEdscr, hbr]; exact hEdU
  have hNe0 : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  obtain ⟨hd, hn⟩ := hW.1 el hel
  have hAgreeM : Agree Iesb.entryReadLocs sX.regs mid.regs := by rw [hmu]; exact hAgree
  have hResM : W.restore sX.regs mid.regs = sX.regs := by rw [hmu]; exact hres
  have hTMem : Cycle.TakenMem sX mid := takenMem_congr hmm hmt (takenMem_of_inv hInvB)
  refine ⟨Cycle.ExceptionClass.ofException rec.exceptype, ?_, t, hSyncEnd, hEdFinal⟩
  refine ⟨el, rec, before.regs._PC, off, hel.elim Or.inl (fun h2 => Or.inr (Or.inl h2)), rfl, hEL,
    ?_, hFar⟩
  exact receipt_transport_dedup W el rec before.regs._PC off hNe0 sX mid tE hW.2.1 hW.2.2 hd hn
    ha64 hAgreeM hResM hTMem hRec

/-- D899: discharges `S3V2Top.Leaves.dcByVa_sysLeafOK`. -/
theorem dcByVa_sysLeafOK_proved [hDC : IsaWitness.ModelIface.Step.S3DcVa.Facts]
    [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    (hS6 : s6_exceptionEntry_stmt) :
    DcVa.S3V2F.dcByVa_sysLeafOK := by
  intro W sX hFp ha64 hDc leaf hMem el op0 op1 crn op2 crm t ht u hI
  have hIw : ∀ v, ExecInvW W sX v → ExecW sX v := fun _ hv => hv.1.1
  have hEd : EdscrPreserved12 := fun el' rec ret off s t' hel' hc hq hNoBrbe hrun =>
    hEl3.takeException_preserves_edscr el' rec ret off s t'
      (hel'.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hc hq hNoBrbe hrun
  have hEl2Eq : ∀ v, ExecInvW W sX v → SimdAccess.el2At v.regs = SimdAccess.el2At sX.regs := by
    intro v hv
    have hA := hv.1.2
    have hF : sX.regs.FeatureImpl = v.regs.FeatureImpl := by
      have := congrArg (fun q : Regs => q.FeatureImpl)
        (hA (.field .FeatureImpl) (by unfold Iesb.entryReadLocs; decide))
      simpa [Loc.copy] using this
    have hS : sX.regs.bank_BitVec_64 .SCR_EL3 = v.regs.bank_BitVec_64 .SCR_EL3 := by
      have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
        (hA (.bBitVec_64 .SCR_EL3) (by unfold Iesb.entryReadLocs; decide))
      simpa [Loc.copy] using this
    unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
      SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
    simp only [hF, Register.SCR_EL3, Regs.ref_BitVec_64, hS]
  have hAbort : ∀ v va fault before, ExecInvW W sX v →
      TranslationFaultShape fault → (fault.access.acctype == .AccessType_IFETCH) = false →
      before.regs = v.regs → before.tags = v.tags → Cycle.TakenInv sX before →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        CallTaken W sX final := by
    intro v va fault before hv hShape hData hbr hbt hInvB
    obtain ⟨final, mid, el', rec, off, hrun, hel, hEl2, hEL, hmr, hmm, hmt, hRec, hFar, hEdF⟩ :=
      hDC.dataAbort_receipt hS6 hEd hv va fault hShape hData hbr hbt
    exact ⟨final, hrun, Or.inl (excTakenDone_of_receipt12 hFp ha64 hv hbr hbt hInvB hmr hmm hmt
      hel hEL hEl2 hFar hRec hEdF)⟩
  have hTrap : ∀ v target, ExecInvW W sX v →
      (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
      ∃ final,
        AArch64_SystemAccessTrap target 24 v = .error (.User (.Error_ExceptionTaken ())) final ∧
        CallTaken W sX final := by
    intro v target hv hT
    obtain ⟨final, mid, rec, hrun, htype, hEL, hmr, hmm, hmt, hRec, hEdF⟩ :=
      hDC.sysTrap24_receipt hEd hv target hT
    have hel : target = 1#2 ∨ target = 2#2 := hT.elim Or.inl (fun h2 => Or.inr h2.1)
    have hEl2 : target = EL2 → SimdAccess.el2At v.regs = true := by
      intro h2
      rcases hT with h1 | ⟨_, he2⟩
      · exact absurd (h1.symm.trans h2) (by decide)
      · exact (hEl2Eq v hv).trans he2
    have hNoFar : reportsFar rec.exceptype = true →
        final.regs.bank_BitVec_64 (Cycle.farOf target) = rec.vaddress := by
      rw [htype]; intro h; cases h
    exact ⟨final, hrun, Or.inl (excTakenDone_of_receipt12 hFp ha64 hv rfl rfl hv.1.1.2.2.2.2.2
      hmr hmm hmt hel hEL hEl2 hNoFar hRec hEdF)⟩
  have hTr : DcTrContract W sX (ExecW sX) (CallTaken W sX) :=
    ⟨fun cr va sz v hv =>
      ⟨(hDc.1 cr va sz v hv).1, fun e v' he =>
        runOK2_to_stepOK (runOK2_weaken_taken_local (fun _ => Or.inl)
          ((hDc.1 cr va sz v hv).2 e v' he))⟩,
     fun cr va sz v hv =>
      ⟨(hDc.2 cr va sz v hv).1, fun e v' he =>
        runOK2_to_stepOK (runOK2_weaken_taken_local (fun _ => Or.inl)
          ((hDc.2 cr va sz v hv).2 e v' he))⟩⟩
  exact stepOK_to_runOK2 (hDC.dcByVa_leaves hIw hAbort hTrap hTr leaf hMem el op0 op1 crn op2 crm t
    ht u hI)

end IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
