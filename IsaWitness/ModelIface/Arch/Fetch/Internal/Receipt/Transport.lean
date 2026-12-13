/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryFps
import all IsaWitness.ModelIface.Arch.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesEarly
public import IsaWitness.ModelIface.Arch.Exception.Internal.BranchAddrCongr
public import IsaWitness.ModelIface.Arch.Exception.Internal.PcFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.ReadsExist
public import IsaWitness.ModelIface.Arch.Exception.Internal.EsrTrace
public import IsaWitness.ModelIface.Arch.Exception.Internal.EcCongr
import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
import all IsaWitness.ModelIface.Arch.Exception.Internal.SpsrValues
public import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32
public import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.TransportDefs
import all IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.TransportDefs

/-!
# Receipt transport (draft; statement under review)

An observed entry's receipt, measured from the state `e` the entry runs from, transported to an
    earlier state `s`
that differs from `e` only on entry-inert registers (and in its choice / event fields).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception

namespace IsaWitness.Std.Exception.Iesb
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
set_option autoImplicit false

public noncomputable section

/-- The unfolding of `entryInertLocs` (it is not exposed). -/
theorem entryInertLocs_eq : entryInertLocs =
  [.bBool .InGuardedPage, .bBool .«__InstructionStep», .field .BTypeCompatible,
   .field .ShouldAdvanceIT, .field .ShouldAdvanceSS] := by
  unfold entryInertLocs; rfl

/-- The unfolding of `entryReadLocs` (it is not exposed). -/
theorem entryReadLocs_eq : entryReadLocs =
  [.nzcv] ++
  ([PField.D, .A, .I, .F, .EXLOCK, .PAN, .UAO, .DIT, .TCO, .PM, .PPEND, .BTYPE, .ZA, .SM, .ALLINT,
      .SS, .IL, .EL,
    .nRW, .SP, .Q, .GE, .SSBS, .IT, .J, .T, .E, .M].map .pstate) ++
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_32 .SCR, .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .SCTLR_EL3,
   .bBitVec_64 .GCSCR_EL1, .bBitVec_64 .GCSCR_EL2, .bBitVec_64 .GCSCR_EL3,
   .bBitVec_64 .VBAR_EL1, .bBitVec_64 .VBAR_EL2, .bBitVec_64 .VBAR_EL3,
   .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3, .field .«__ThisInstrEnc»] := by
  unfold entryReadLocs; rfl

end

/-- The full footprint with every inert location, for each target level. -/
private def fullFp (el : BitVec 2) : Footprint :=
  entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ entryInertLocs))

set_option maxRecDepth 100000 in
private theorem fullFp_disj (el : BitVec 2) (h : el ≠ 0#2) : (fullFp el).Pairwise Disj := by
  unfold Disj fullFp
  rcases el_cases el h with rfl | rfl | rfl <;> decide

set_option maxRecDepth 100000 in
private theorem fullFp_nodup (el : BitVec 2) (h : el ≠ 0#2) : (fullFp el).Nodup := by
  unfold fullFp
  rcases el_cases el h with rfl | rfl | rfl <;> decide

/-- The transported footprint composes: `e` agrees with `s` off `X`, `t` agrees with `e` off the
entry
footprint, so `t` agrees with `s` off the entry footprint extended by `X`. -/
private theorem restore_compose (X : Footprint) (hX : X.Sublist entryInertLocs) (el : BitVec 2) (hel
    : el ≠ 0#2)
    (s e t : Regs) (h1 : X.restore s e = s)
    (h2 : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).restore e t = e) :
    (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))).restore s t = s := by
  have hBF : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++
      X))).Sublist (fullFp el) := by
    unfold fullFp entryFootprint
    exact List.Sublist.append_left (List.Sublist.append_left (List.Sublist.append_left hX _) _) _
  have hAB : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).Sublist
      (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))) := by
    unfold entryFootprint
    exact List.Sublist.append_left (List.Sublist.append_left (List.sublist_append_left _ _) _) _
  have hXB : X.Sublist (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++
      X))) := by
    unfold entryFootprint
    exact (List.sublist_append_right _ _).trans ((List.sublist_append_right _
        _).trans (List.sublist_append_right _ _))
  have hdisj := (fullFp_disj el hel).sublist hBF
  have hnodup := (fullFp_nodup el hel).sublist hBF
  have hse := restore_mono X (hnodup.sublist hXB) _ hXB.subset hdisj s e h1
  have het := restore_mono _ (hnodup.sublist hAB) _ hAB.subset hdisj e t h2
  exact restore_trans hdisj s e t hse het

/-- A register projection that every inert copy leaves unchanged is unchanged by restoring any inert
list. -/
private theorem proj_restore {α : Type} (f : Regs → α)
    (hf : ∀ l ∈ entryInertLocs, ∀ a b : Regs, f (l.copy a b) = f b) :
    ∀ (X : Footprint), (∀ l ∈ X, l ∈ entryInertLocs) → ∀ a b : Regs, f (X.restore a b) = f b := by
  intro X
  induction X with
  | nil => intro _ a b; rfl
  | cons l X ih =>
    intro hX a b
    have hl := hX l (List.mem_cons_self ..)
    have hX' : ∀ l' ∈ X, l' ∈ entryInertLocs := fun l' h' => hX l' (List.mem_cons_of_mem _ h')
    show f (List.foldl (fun r l => l.copy a r) (l.copy a b) X) = f b
    exact (ih hX' a (l.copy a b)).trans (hf l hl a b)

/-- Projections agree at `e` and `s` when `e` agrees with `s` off an inert `X`. -/
private theorem proj_agree {α : Type} (f : Regs → α)
    (hf : ∀ l ∈ entryInertLocs, ∀ a b : Regs, f (l.copy a b) = f b)
    (X : Footprint) (hX : X.Sublist entryInertLocs) (s e : Regs) (hregs : X.restore s e =
        s) : f e = f s := by
  have := proj_restore f hf X (fun l hl => hX.subset hl) s e
  rw [hregs] at this
  exact this.symm

private theorem pstate_inert : ∀ l ∈ entryInertLocs, ∀ a b : Regs, (l.copy a
    b).PSTATE = b.PSTATE := by
  intro l hl a b
  simp only [entryInertLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;> rfl


private theorem readProj_inert : ∀ l ∈ entryInertLocs, ∀ a b : Regs, readProj (l.copy a
    b) = readProj b := by
  intro l hl a b
  simp only [entryInertLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem cfg_of_proj {e s : State} (h : readProj e.regs = readProj
    s.regs) : cfg e = cfg s := by
  simp only [readProj, Prod.mk.injEq] at h
  obtain ⟨hP, hF, h1, h2, h3, h4, h5, -, h7, h8, h9, -, -, -, -, -, -, -⟩ := h
  simp only [cfg, hP, hF, h1, h2, h3, h4, h5, h7, h8, h9]

private theorem cfg_entryView_of {e s : State} (el : BitVec 2) (h : cfg e = cfg s) :
    cfg (entryView el e) = cfg (entryView el s) := by
  simp only [cfg, entryView, Prod.mk.injEq] at h ⊢
  obtain ⟨-, -, rest⟩ := h
  exact ⟨trivial, trivial, rest⟩

private theorem queryD_cfg {α : Type} (x : SailM α) {e s : State} {v : α}
    (tr : ∀ ta, x e = .ok v ta → QueryD x s v) (h : QueryD x e v) : QueryD x s v := by
  obtain ⟨ta, hrun, -⟩ := h
  exact tr ta hrun

private theorem query_feat (x : SailM Bool) (f : Feature) (hrun : ∀ s : State, x s = .ok (featureAt
    s.regs f) s)
    {e s : State} (hF : e.regs.FeatureImpl = s.regs.FeatureImpl) {b : Bool} (h : Query x e
        b) : Query x s b := by
  unfold Query at h ⊢
  rw [hrun] at h ⊢
  have hb : featureAt e.regs f = b := (EStateM.Result.ok.inj h).1
  rw [← hb]
  unfold featureAt
  rw [hF]

private theorem sctlr_transport (el : BitVec 2) (hel : el ≠ 0#2) {e s : State}
    (hS1 : e.regs.bank_BitVec_64 .SCTLR_EL1 = s.regs.bank_BitVec_64 .SCTLR_EL1)
    (hS2 : e.regs.bank_BitVec_64 .SCTLR_EL2 = s.regs.bank_BitVec_64 .SCTLR_EL2)
    (hS3 : e.regs.bank_BitVec_64 .SCTLR_EL3 = s.regs.bank_BitVec_64 .SCTLR_EL3)
    {v : BitVec 64} (h : QueryD (SCTLR_read el) e v) : QueryD (SCTLR_read el) s v := by
  have hne : el ≠ EL0 := by simpa [EL0] using hel
  obtain ⟨ta, hrun, -⟩ := h
  rw [sctlr_entry_run el e hne] at hrun
  have hv : entrySctlr el e.regs = v := (EStateM.Result.ok.inj hrun).1
  refine ⟨bumpState 667 s, sctlr_entry_run el s hne |>.trans ?_, rfl, rfl, rfl, rfl⟩
  rw [← hv]
  congr 1
  unfold entrySctlr
  change (if el = EL1 then s.regs.bank_BitVec_64 .SCTLR_EL1 else
    if el = EL2 then s.regs.bank_BitVec_64 .SCTLR_EL2 else s.regs.bank_BitVec_64 .SCTLR_EL3) =
    (if el = EL1 then e.regs.bank_BitVec_64 .SCTLR_EL1 else
    if el = EL2 then e.regs.bank_BitVec_64 .SCTLR_EL2 else e.regs.bank_BitVec_64 .SCTLR_EL3)
  rw [hS1, hS2, hS3]

private def vbarOf (el : BitVec 2) (r : Regs) : BitVec 64 :=
  if el = EL1 then r.bank_BitVec_64 .VBAR_EL1 else
    if el = EL2 then r.bank_BitVec_64 .VBAR_EL2 else r.bank_BitVec_64 .VBAR_EL3

private theorem vbar_run (el : BitVec 2) (hel : el ≠ 0#2) (s : State) :
    VBAR_read el s = .ok (vbarOf el s.regs) (bumpState 706 s) := by
  rcases el_cases el hel with rfl | rfl | rfl <;>
  simp (config := { decide := true }) only [VBAR_read, bind, EStateM.bind, ArmFull.occLabel,
      occLabel_run,
      ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, readReg,
          PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, vbarOf, bumpState,
      ite_true, ite_false] <;> rfl

private theorem vbar_transport (el : BitVec 2) (hel : el ≠ 0#2) {e s : State}
    (h1 : e.regs.bank_BitVec_64 .VBAR_EL1 = s.regs.bank_BitVec_64 .VBAR_EL1)
    (h2 : e.regs.bank_BitVec_64 .VBAR_EL2 = s.regs.bank_BitVec_64 .VBAR_EL2)
    (h3 : e.regs.bank_BitVec_64 .VBAR_EL3 = s.regs.bank_BitVec_64 .VBAR_EL3)
    {v : BitVec 64} (h : QueryD (VBAR_read el) e v) : QueryD (VBAR_read el) s v := by
  obtain ⟨ta, hrun, -⟩ := h
  rw [vbar_run el hel e] at hrun
  have hv : vbarOf el e.regs = v := (EStateM.Result.ok.inj hrun).1
  refine ⟨bumpState 706 s, (vbar_run el hel s).trans ?_, rfl, rfl, rfl, rfl⟩
  rw [← hv]
  simp only [vbarOf, h1, h2, h3]

private theorem ba_transport (va : BitVec 64) (el : BitVec 2) (hel : el ≠ 0#2) {a b : State}
    (hb : baR a = baR b) {v : BitVec 64} (h : QueryD (AArch64_BranchAddr va el) a v) :
    QueryD (AArch64_BranchAddr va el) b v := by
  obtain ⟨ta, hrun, -⟩ := h
  exact queryD_transfer _ (branchAddr_rmte va el) a b v ta (branchAddr_congr va el hel a b hb) hrun

variable [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]

private theorem ec_transport (x : Exception) (el : BitVec 2) {e s : State} (hws : ecRead e = ecRead
    s)
    {v : Int × BitVec 1} (h : QueryD (AArch64_ExceptionClass x el) e v) :
    QueryD (AArch64_ExceptionClass x el) s v := by
  obtain ⟨ta, hrun, -⟩ := h
  exact queryD_transfer _ (ec_rmte x el) e s v ta
    (ec_congr _ el e s (congrArg (fun p => p.1.EL) hws) (congrArg (fun p => p.1.nRW) hws)
      (congrArg (fun p => p.2.1) hws) (congrArg (fun p => p.2.2) hws)) hrun

private theorem reads_transport (q : EntryQ) (el : BitVec 2) (rec : ExceptionRecord) (off :
    Int) (hel : el ≠ 0#2)
    (e s : State) (ha64 : s.regs.PSTATE.nRW = 0#1) (hp : readProj e.regs = readProj s.regs)
    (h : q.Reads el rec off e) : q.Reads el rec off s := by
  have hp' := hp
  simp only [readProj, Prod.mk.injEq] at hp'
  obtain ⟨hP, hF, -, -, -, hS1, hS2, hS3, -, -, -, hV1, hV2, hV3, -, -, -, hEnc⟩ := hp'
  have hcfg : cfg e = cfg s := cfg_of_proj hp
  have hws : ecRead e = ecRead s := by simp only [ecRead, hP, hF, hEnc]
  have hba : baR (entryView el e) = baR (entryView el s) := by
    simp only [readProj, Prod.mk.injEq] at hp
    obtain ⟨-, hF, h1, h2, h3, -, -, -, -, -, -, -, -, -, t1, t2, t3, -⟩ := hp
    simp only [baR, entryView, hF, h1, h2, h3, t1, t2, t3]
  obtain ⟨hpsr, hbti, hpan, huao, hssbs, hmte, hgcs, hsctlr, hvbar, hnv2, hec, hpc, hnva, hlo, hexl,
      hnmi, hpanS⟩ := h
  refine ⟨savedPsr_query_congr e s hP hF ha64 hpsr,
    query_feat _ .FEAT_BTI
      (fun x => by unfold HaveBTIExt; exact isFeatureImplemented_run _ x) hF hbti,
    query_feat _ .FEAT_PAN
      (fun x => by unfold HavePANExt; exact isFeatureImplemented_run _ x) hF hpan,
    query_feat _ .FEAT_UAO
      (fun x => by unfold HaveUAOExt; exact isFeatureImplemented_run _ x) hF huao,
    query_feat _ .FEAT_SSBS
      (fun x => by unfold HaveSSBSExt; exact isFeatureImplemented_run _ x) hF hssbs,
    query_feat _ .FEAT_MTE
      (fun x => by unfold HaveMTEExt; exact isFeatureImplemented_run _ x) hF hmte,
    query_feat _ .FEAT_GCS (fun x => by unfold HaveGCS; exact isFeatureImplemented_run _ x) hF hgcs,
    sctlr_transport el hel hS1 hS2 hS3 hsctlr,
    vbar_transport el hel hV1 hV2 hV3 hvbar,
    query_feat _ .FEAT_NV2
      (fun x => by unfold HaveNV2Ext; exact isFeatureImplemented_run _ x) hF hnv2,
    fun hrep => ec_transport _ el hws (hec hrep),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP] at hpc
    exact ba_transport _ el hel hba hpc
  · obtain ⟨ta, hr, -⟩ := hnva
    exact nva_queryD el e s hcfg _ ta hr
  · intro hlt
    obtain ⟨ta, hr, -⟩ := hlo (by rw [hP]; exact hlt)
    exact IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open.lo32_queryD el e s hcfg _ ta
        hr
  · intro hg hEL
    obtain ⟨ta, hr, -⟩ := hexl hg (by rw [hP]; exact hEL)
    exact exl_queryD e s hcfg _ ta hr
  · obtain ⟨ta, hr, -⟩ := hnmi
    exact nmi_queryD el (entryView el e) (entryView el s) (cfg_entryView_of el hcfg) _ ta hr
  · obtain ⟨ta, hr, -⟩ := hpanS
    exact pan_queryD (entryView el e) (entryView el s) (cfg_entryView_of el hcfg) _ ta hr

private theorem procState_ext (p q : ProcState) (hn : p.N = q.N ∧ p.Z = q.Z ∧ p.C = q.C ∧ p.V = q.V)
    (h : ∀ f : PField, f.get p = f.get q) : p = q := by
  have kD := h .D; have kA := h .A; have kI := h .I; have kF := h .F; have kEX := h .EXLOCK
  have kPAN := h .PAN; have kUAO := h .UAO; have kDIT := h .DIT; have kTCO := h .TCO; have kPM := h
      .PM
  have kPP := h .PPEND; have kBT := h .BTYPE; have kZA := h .ZA; have kSM := h .SM; have kAI := h
      .ALLINT
  have kSS := h .SS; have kIL := h .IL; have kEL := h .EL; have kRW := h .nRW; have kSP := h .SP
  have kQ := h .Q; have kGE := h .GE; have kSSBS := h .SSBS; have kIT := h .IT; have kJ := h .J
  have kT := h .T; have kE := h .E; have kM := h .M
  obtain ⟨hN, hZ, hC, hV⟩ := hn
  cases p; cases q
  simp only [PField.get] at *
  subst_vars
  rfl

/-- Agreement on `entryReadLocs` fixes every register an entry query reads. -/
private theorem readProj_of_agree {a b : Regs} (h : Agree entryReadLocs a
    b) : readProj b = readProj a := by
  have hn := congrArg (fun r : Regs => r.PSTATE) (h .nzcv (by decide))
  simp only [Loc.copy] at hn
  have hP : a.PSTATE = b.PSTATE := procState_ext _ _
    ⟨by have h' := congrArg ProcState.N hn; exact h', by have h' := congrArg ProcState.Z hn; exact
        h',
     by have h' := congrArg ProcState.C hn; exact h', by have h' := congrArg ProcState.V hn; exact
         h'⟩
    (fun f => IsaWitness.Shim.IsaWitness.Std.SimdAccess.agree_pstateField h f (by cases f <;>
        decide))
  have hF := IsaWitness.Shim.IsaWitness.Std.SimdAccess.agree_features h (by decide)
  have hI : a.«__ThisInstrEnc» = b.«__ThisInstrEnc» := by
    have h' := congrArg (fun r : Regs => r.«__ThisInstrEnc») (h (.field .«__ThisInstrEnc») (by
        decide))
    simpa [Loc.copy] using h'
  have b64 (k : Bank_BitVec_64) (hk : Loc.bBitVec_64 k ∈ entryReadLocs) := agree_b64 h k hk
  simp only [readProj, hP, hF, hI, agree_b32 h .SCR (by decide), b64 .SCR_EL3 (by decide),
    b64 .HCR_EL2 (by decide), b64 .SCTLR_EL1 (by decide), b64 .SCTLR_EL2 (by
        decide), b64 .SCTLR_EL3 (by decide),
    b64 .GCSCR_EL1 (by decide), b64 .GCSCR_EL2 (by decide), b64 .GCSCR_EL3 (by decide),
    b64 .VBAR_EL1 (by decide), b64 .VBAR_EL2 (by decide), b64 .VBAR_EL3 (by decide),
    b64 .TCR_EL1 (by decide), b64 .TCR_EL2 (by decide), b64 .TCR_EL3 (by decide)]

/-- **The entry queries transport along agreement on the entry reads.** -/
public theorem reads_transport_agree (q : EntryQ) (el : BitVec 2) (rec : ExceptionRecord) (off :
    Int) (hel : el ≠ 0#2)
    (s e : State) (ha64 : s.regs.PSTATE.nRW = 0#1) (hview : Agree entryReadLocs s.regs e.regs)
    (h : q.Reads el rec off e) : q.Reads el rec off s :=
  reads_transport q el rec off hel e s ha64 (readProj_of_agree hview) h

public theorem restore_compose_gen (X : Footprint) (el : BitVec 2)
    (hdisj : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++
        X))).Pairwise Disj)
    (hnodup : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))).Nodup)
    (s e t : Regs) (h1 : X.restore s e = s)
    (h2 : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).restore e t = e) :
    (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))).restore s t = s := by
  have hAB : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).Sublist
      (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))) := by
    unfold entryFootprint
    exact List.Sublist.append_left (List.Sublist.append_left (List.sublist_append_left _ _) _) _
  have hXB : X.Sublist (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++
      X))) := by
    unfold entryFootprint
    exact (List.sublist_append_right _ _).trans ((List.sublist_append_right _
        _).trans (List.sublist_append_right _ _))
  have hse := restore_mono X (hnodup.sublist hXB) _ hXB.subset hdisj s e h1
  have het := restore_mono _ (hnodup.sublist hAB) _ hAB.subset hdisj e t h2
  exact restore_trans hdisj s e t hse het

public noncomputable section

/-- **Receipt transport.** An observed entry's receipt measured from the state `e` it runs from is a
receipt
measured from any earlier `s` that agrees with `e` off an entry-inert footprint `X` (memory and tags
    equal; choice
state, events and counters unconstrained), with `X` added to the receipt's footprint. -/
theorem receipt_transport (X : Footprint) (hX : X.Sublist entryInertLocs)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (hel : el ≠ 0#2) (s e t :
        State)
    (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hregs : X.restore s.regs e.regs = s.regs) (hmem : e.mem = s.mem) (htags : e.tags = s.tags)
    (h : Receipt entrySub el rec ret off e t) :
    Receipt { entrySub with spe := entrySub.spe ++ X } el rec ret off s t := by
  obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hp : readProj e.regs = readProj s.regs := proj_agree readProj readProj_inert X hX s.regs
      e.regs hregs
  have hP : e.regs.PSTATE = s.regs.PSTATE := congrArg (fun p => p.1) hp
  refine ⟨q, d, reads_transport q el rec off hel e s ha64 hp hR, h1, h2, ?_, h4, h5, ?_,
    h7.trans hmem, h8.trans htags⟩
  · rw [h3, hP]
  · exact restore_compose X hX el hel s.regs e.regs t.regs hregs h6

/-- **Receipt monotonicity in the footprint extension.** A receipt with extension `X` (inert) is one
with any
larger extension `Y` whose combined footprint stays pairwise disjoint. -/
theorem receipt_mono (X Y : Footprint) (hX : X.Sublist entryInertLocs) (hXY : X ⊆ Y)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (hel : el ≠ 0#2) (s t :
        State)
    (hY : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ Y))).Pairwise Disj)
    (h : Receipt { entrySub with spe := entrySub.spe ++ X } el rec ret off s t) :
    Receipt { entrySub with spe := entrySub.spe ++ Y } el rec ret off s t := by
  obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hBF : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++
      X))).Sublist (fullFp el) := by
    unfold fullFp entryFootprint
    exact List.Sublist.append_left (List.Sublist.append_left (List.Sublist.append_left hX _) _) _
  have hsub : entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X)) ⊆
      entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ Y)) := by
    unfold entryFootprint
    refine List.append_subset.2 ⟨List.subset_append_left _ _, fun l hl => List.mem_append_right _
        ?_⟩
    simp only [List.mem_append] at hl ⊢
    rcases hl with h | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hXY h))
  exact ⟨q, d, hR, h1, h2, h3, h4, h5,
    restore_mono _ ((fullFp_nodup el hel).sublist hBF) _ hsub hY s.regs t.regs h6, h7, h8⟩

/-- **Receipt transport, general footprint.** As `receipt_transport`, for any extension `X` that
keeps the
combined footprint pairwise disjoint and duplicate-free, provided `e` agrees with `s` on everything
    the entry
reads (`entryReadLocs`). -/
theorem receipt_transport_gen (X : Footprint)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (hel : el ≠ 0#2) (s e t :
        State)
    (hdisj : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++
        X))).Pairwise Disj)
    (hnodup : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))).Nodup)
    (ha64 : s.regs.PSTATE.nRW = 0#1) (hview : Agree entryReadLocs s.regs e.regs)
    (hregs : X.restore s.regs e.regs = s.regs) (hmem : e.mem = s.mem) (htags : e.tags = s.tags)
    (h : Receipt entrySub el rec ret off e t) :
    Receipt { entrySub with spe := entrySub.spe ++ X } el rec ret off s t := by
  obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hp : readProj e.regs = readProj s.regs := readProj_of_agree hview
  have hP : e.regs.PSTATE = s.regs.PSTATE := congrArg (fun p => p.1) hp
  refine ⟨q, d, reads_transport q el rec off hel e s ha64 hp hR, h1, h2, ?_, h4, h5, ?_,
    h7.trans hmem, h8.trans htags⟩
  · rw [h3, hP]
  · exact restore_compose_gen X el hdisj hnodup s.regs e.regs t.regs hregs h6

end


end IsaWitness.Std.Exception.Iesb
