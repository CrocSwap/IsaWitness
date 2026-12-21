/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsFault
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcLoop
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcS1
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcPerms
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlignment
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlt
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFull
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopAddr

/-! # The exact logged cache walk update (Row 182), shared by `Export.UserCacheWalkUpdate` and
`Export.OriginsSupply` (C8: an export module imports no other export module) -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate.Loop.StageLoopBodies

namespace IsaWitness.ModelIface.Arch.Origins.CacheWalkLogged

private def DcS1PostLogged (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg)
    (f : FaultRecord) (t : State) (r : FaultRecord × AddressDescriptor) (u : State) : Prop :=
  let R := translate c (memOf s) (accessOf acc true) va
  ∃ o up evs, S1Out s va acc c f o r ∧ FrameUpd c.ee t u evs up ∧
    DcEvidence c (memOf s) acc va o up ∧
    memAccesses evs = accessesOf R up ∧
    (∀ lu, up = some lu → lu.addr ∈ R.reads)

private theorem dc_of_s1Post_logged {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {f : FaultRecord} {t u : State} {r : FaultRecord × AddressDescriptor}
    (hk : DcKind acc) (h : S1Post s va acc true c f t r u) :
    DcS1PostLogged s va acc c f t r u := by
  obtain ⟨alt, ha, evs, ho, hf, hm⟩ := h
  rw [hk.leafBase_eq] at hf
  refine ⟨alt.outcome, alt.update, evs, ho, hf,
    ⟨fun _ hu => ⟨_, alt, ha, hu⟩,
     fun _ _ _ _ _ _ => ⟨alt, ha, rfl⟩,
     fun k l he => translate_fault_level_bound _ _ _ _ _ k l ha he⟩,
    hm, ?_⟩
  intro lu hlu
  exact (updateIsFlags c (memOf s) (accessOf acc true) va alt lu ha hlu).2.1

private theorem s1translate_cache_logged
    {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams}
    (F : CfgFacts s va c wp0) (hs0 : s.regs = s0.regs)
    {acc : AccessDescriptor} (I : DcScope s va acc c)
    (f : FaultRecord) (hf : f.statuscode = Fault.Fault_None)
    (t : State) (ht : t.regs = s0.regs) (hm : t.mem = s.mem) :
    Runs (AArch64_S1Translate f c.regime va true acc) t (DcS1PostLogged s va acc c f t) := by
  rw [funext (Loop.StageLoopBodies.s1_source f c.regime va true acc)]
  refine Runs.run ?_
  simp only []
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t1 g1 =>
    RunsE.liftFrame (FrameOk.undefAccD _) fun da t2 g2 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t3 g3 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun b1 t4 g4 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t5 g5 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun b2 t6 g6 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t7 g7 =>
    RunsE.liftFrame (FrameOk.undefTLBL _) fun _ t8 g8 => ?_))
  have G8 : Frame t t8 := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans
      g8))))))
  have hs8 : t8.regs = s0.regs := by rw [G8.1, ht]
  have hen : EvalTo (AArch64_S1Enabled c.regime acc.acctype) s0 true :=
    EvalTo.ofDetH (s1en_det _ F.v1 _ s0) I.s1on hs0
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hen hs8 fun t9 g9 => ?_))
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hs9 : t9.regs = s0.regs := by rw [g9.1, hs8]
  rw [I.nonsecure]
  obtain ⟨w, t10, hrun, g10, hw⟩ := wp_det F hs0 t9 hs9
  refine RunsE.bind (RunsE.lift ⟨w, t10, hrun, ?_⟩)
  have hd128 : w.d128 = 0#1 := by
    have hp := hw; simp only [wpProj, Prod.mk.injEq] at hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, p13, -⟩ := hp
    have zero := F.zero; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at zero
    rw [p13, zero.1]
  have H : L4Hyp s s0 va c wp0 w := ⟨F, hs0, hw, disch_ok _ F.v1 va t9 w t10 hrun hd128,
    by rw [← hs0]; exact ⟨I.execEL0, I.aarch64, I.aa64el0, I.noA32⟩⟩
  have hs10 : t10.regs = s0.regs := by rw [g10.1, hs9]
  obtain ⟨mn, mx, hmn, hmx, h3, h4⟩ := txsz_eval H
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hmn hs10 fun t11 g11 => ?_))
  have hs11 : t11.regs = s0.regs := by rw [g11.1, hs10]
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hmx hs11 fun t12 g12 => ?_))
  have hs12 : t12.regs = s0.regs := by rw [g12.1, hs11]
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo (txszFaults_eval H) hs12 fun t13 g13 => ?_))
  have hs13 : t13.regs = s0.regs := by rw [g13.1, hs12]
  simp only [Bool.false_eq_true, ite_false]
  rw [txsz_clamp w mn mx h3 h4, H.vaOOR acc true, H.e0pd, I.el0]
  simp only [beq_self_eq_true, Bool.true_and]
  have G13 : Frame t t13 := G8.trans (g9.trans (g10.trans (g11.trans (g12.trans g13))))
  by_cases hv : c.vaOutOfRange (accessOf acc true) va = true
  · simp only [hv, ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
    apply dc_of_s1Post_logged I.kind
    exact S1Post.early (by simp [hv]) (G13.trans g14) _ rfl rfl rfl rfl rfl
  simp only [hv, Bool.false_eq_true, ite_false]
  by_cases he : c.e0pd = true
  · simp only [he, ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
    apply dc_of_s1Post_logged I.kind
    exact S1Post.early (by simp [he]) (G13.trans g14) _ rfl rfl rfl rfl rfl
  simp only [he, Bool.false_eq_true, ite_false]
  have htme : ∀ u : State, HaveTME () u = .ok (featureAt u.regs .FEAT_TME) u := fun u => by
    unfold HaveTME; exact Exception.isFeatureImplemented_run _ _
  have hsve : ∀ u : State, HaveSVE () u = .ok (featureAt u.regs .FEAT_SVE) u := fun u => by
    unfold HaveSVE; exact Exception.isFeatureImplemented_run _ _
  obtain ⟨htr, hnf, hff, -⟩ := I.plain
  refine RunsE.bind (RunsE.bind (RunsE.lift ⟨_, t13, htme t13, ?_⟩))
  dsimp only
  simp only [pure_bind, htr, Bool.and_false]
  refine RunsE.pure ?_
  simp only [Bool.false_eq_true, ite_false]
  refine RunsE.bind (RunsE.bind (RunsE.lift ⟨_, t13, hsve t13, ?_⟩))
  dsimp only
  simp only [hnf, hff, Bool.false_and, Bool.and_false, Bool.or_false]
  refine RunsE.pure ?_
  simp only [Bool.false_eq_true, ite_false]
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t14 g14 =>
    RunsE.liftFrame (FrameOk.undefAD _) fun dip t15 g15 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t16 g16 =>
    RunsE.liftFrame (FrameOk.undefTTWS _) fun ws t17 g17 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t18 g18 =>
    RunsE.liftFrame (FrameOk.undefBvAt _ _) fun desc t19 g19 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t20 g20 =>
    RunsE.liftFrame (FrameOk.undefBvAt _ _) fun nd t21 g21 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t22 g22 =>
    RunsE.liftFrame (FrameOk.undefBvAt _ _) fun md t23 g23 => ?_))
  have GL : Frame t t23 := G13.trans (g14.trans (g15.trans (g16.trans (g17.trans (g18.trans
      (g19.trans (g20.trans (g21.trans (g22.trans g23)))))))))
  have hsL : t23.regs = s0.regs := by rw [GL.1, ht]
  have hmL : t23.mem = s.mem := by rw [GL.2.1, hm]
  have hmo : memOf t23 = memOf s := by unfold memOf; rw [hmL]
  rw [s1_body_clamp c.regime va true acc w mn mx h3 h4]
  have hvf : c.vaOutOfRange (accessOf acc true) va = false := Bool.eq_false_iff.mpr hv
  have hef : c.e0pd = false := Bool.eq_false_iff.mpr he
  by_cases hepd : c.epd = true
  · refine RunsE.bind (dc_s1loop_epd H I ⟨_, hvf⟩ true hepd _ _ _ _ _ _ _ _ _ t23 hsL
      fun ad t' g => ?_)
    apply dc_of_s1Post_logged I.kind
    exact S1Post.early (by simp [hepd]) (GL.trans g) _ rfl rfl rfl rfl rfl
  have hepf : c.epd = false := Bool.eq_false_iff.mpr hepd
  have hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false := by
    simp [hepf, hvf, hef]
  refine RunsE.bind (dc_s1loop dc_checkPerms_ok dc_alignment_ok H I hpre _ _ _ _ _ _ _ _ _
    (by exact hf) t23 hsL hmL ?_ (fun H' => accTTE_ok H' acc) ?_)
  · intro k l t' evs ad hw hfe hl
    rw [hmo] at hw hl
    apply dc_of_s1Post_logged I.kind
    exact S1Post.walkErr hpre hw (by simpa using GL.ev.trans hfe) hl _
      (faultCode_eq k) rfl rfl rfl rfl
  · intro x u hx
    obtain ⟨lvl, a, d, tp, p, f2, af, db, evs, cas, hw, hlog, hleaf, hpr, hf2, hfault, hflags, hfu,
        hcas⟩ := hx
    rw [hmo] at hw hlog
    obtain ⟨da', ipa', dsc', f2', md', nd', a64', al2', ws'⟩ := x
    simp only at hf2 hleaf
    subst hf2
    have hsu : u.regs = (regsAt acc d s0).regs := hfu.1.trans (regsAt_regs hsL)
    have E : S1Env (envOf H) acc va permRel :=
      mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure ⟨_, hvf⟩
    have prem : f2'.statuscode = Fault.Fault_None →
        (lvl = 3 ∨ c.blockOK lvl = true) ∧ ws'.level = (lvl : Int) ∧
        ws'.baseaddress.address.toNat = c.leafBase lvl d.toNat ∧
        ws'.baseaddress.paspace = PASpace.PAS_NonSecure ∧
        (ws'.contiguous == 1#1) = c.contiguous lvl d.toNat ∧
        (let attrs := c.attrs (accessOf acc true) d.toNat
         maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws'.memattrs) := fun _ =>
      ⟨hleaf.leaf, hleaf.level, hleaf.base, hleaf.pas, by
          rw [hleaf.contiguous]; exact E.cbVal d lvl,
        leaf_maRel H acc true d ws'.memattrs hleaf.memattrs⟩
    refine RunsE.mono (dc_s1Tail_ok (H.regsAt acc d) acc I.plain.2.2.2.1 true lvl d ws' da' ipa'
        dsc' f2' md' nd' a64' al2' prem u hsu)
      (fun r u' hr => ?_) (fun _ _ h => h.elim)
    obtain ⟨g', hr1, hrA⟩ := hr
    obtain ⟨o, evidence, hout⟩ :=
      dc_leaf_alt c (memOf s) acc I.kind va _ (by exact hf) hpre lvl a d tp hw f2' af db
        hfault hflags
    have hreads : (translate c (memOf s) (accessOf acc true) va).reads =
        (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1 :=
      translate_reads c (memOf s) (accessOf acc true) va (by rw [hpre]; decide)
    refine ⟨o, leafUpdate a d af db, [] ++ (evs ++ cas), ?_, ?_, evidence, ?_, ?_⟩
    · cases o with
      | ok pa ats nG gp =>
        obtain ⟨hs2, hpa, hat, hng, hgp⟩ := hout
        simp only [S1Out]
        refine ⟨by rw [hr1]; exact hs2, ?_⟩
        subst hpa hat hng hgp
        exact (Agrees_regsAt acc d s va c _ _).1 (hrA hs2)
      | fault k l =>
        obtain ⟨h1, h2, h3⟩ := hout
        simp only [S1Out]
        rw [hr1]
        have fields : f2'.secondstage = false ∧ f2'.gpcf.gpf = f.gpcf.gpf := by
          dsimp only at hfault
          by_cases alignedFault : dcAlignFault c acc d = true
          · rw [ite_eq_left alignedFault] at hfault
            have sourceEq := hfault.2 (by rfl)
            rw [sourceEq]
            exact ⟨rfl, rfl⟩
          · rw [ite_eq_right alignedFault] at hfault
            have hp := hfault.1 (by change (f.statuscode == Fault.Fault_None) = true; rw [hf]; rfl)
            exact ⟨hp.2.2.1, hp.2.2.2.1⟩
        exact ⟨h1, h2, h3, fields.1, fields.2⟩
    · have fr := ((GL.ev.regsAt acc d).then_upd hfu).then_frame g'
      simpa only [regsAt, I.kind.nonfetch, Bool.false_eq_true, ite_false] using fr
    · rw [List.nil_append, memAccesses_append, ReadsLog.mem _ _ hlog, hcas, ← hreads]
      cases leafUpdate a d af db <;> rfl
    · intro lu hlu
      rw [hreads, (leafUpdate_bits hlu).1]
      exact (walkFrom_leaf_read c (memOf s) va 4 c.startLevel c.tableBase0 {} lvl a d tp hw).1

private theorem fullTranslate_cache_logged
    {s : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams} (F : CfgFacts s va c wp0)
    {acc : AccessDescriptor} (I : DcScope s va acc c)
    (t : State) (ht : t.regs = s.regs) (hm : t.mem = s.mem) :
    Runs (AArch64_FullTranslate va acc true) t (fun ad u =>
      let R := translate c (memOf s) (accessOf acc true) va
      ∃ o up evs, FullOut s va acc c o ad ∧ FrameUpd c.ee t u evs up ∧
        DcEvidence c (memOf s) acc va o up ∧
        memAccesses evs = accessesOf R up ∧
        (∀ lu, up = some lu → lu.addr ∈ R.reads)) := by
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  obtain ⟨e, he, hne⟩ := F.el2
  have hel2 : EvalTo (EL2Enabled ()) s e := EvalTo.ofDetH (el2Enabled_det _) he rfl
  unfold AArch64_FullTranslate
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t1 f1 => ?_)
  refine Runs.bind (Runs.evalTo hreg (f1.1.trans ht) fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsQ (noFault1_fields_q acc s) (f2.1.trans (f1.1.trans ht))
    fun f t3 f3 hf => ?_)
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t4 f4 => ?_)
  have f14 : Frame t t4 := f1.trans (f2.trans (f3.trans f4))
  refine Runs.bind (Runs.mono
    (s1translate_cache_logged F rfl I f hf.1 t4 (f14.1.trans ht) (f14.2.1.trans hm))
    fun r u hp => ?_)
  obtain ⟨o, up, evs, hout, hupd, hacc, hmemEv, haddr⟩ := hp
  obtain ⟨fault, ipa⟩ := r
  have hupd' : FrameUpd c.ee t u ([] ++ evs) up :=
    FrameEv.then_upd (Frame.ev f14) hupd
  rw [List.nil_append] at hupd'
  have hu : u.regs = s.regs := hupd'.1.trans ht
  cases o with
  | ok pa a nG gp =>
    simp only [S1Out] at hout
    obtain ⟨hn, hag⟩ := hout
    have hfin : ∀ u', Frame u u' → (∃ o up evs, FullOut s va acc c o ipa ∧
        FrameUpd c.ee t u' evs up ∧ DcEvidence c (memOf s) acc va o up ∧
        memAccesses evs = accessesOf (translate c (memOf s) (accessOf acc true) va) up ∧
        (∀ lu, up = some lu → lu.addr ∈ (translate c (memOf s) (accessOf acc true) va).reads)) :=
      fun u' g =>
      ⟨.ok pa a nG gp, up, evs, ⟨hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2⟩,
        hupd'.then_frame g, hacc, hmemEv, haddr⟩
    have hn' : (fault.statuscode != Fault.Fault_None) = false := by
      rw [hn]; rfl
    simp only [hn', Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.evalTo hel2 hu fun u1 g1 => ?_)
    refine Runs.bind (Runs.assert (by rw [I.nonsecure]; rfl) ?_)
    rcases regime_v1_cases F.v1 with hr | hr
    · rw [hr]
      refine Runs.bind (Runs.pure ?_)
      exact Runs.pure (hfin u1 g1)
    · rw [hr]
      have he0 : e = false := by rw [hr] at hne; simpa [isEL10] using hne
      refine Runs.bind (Runs.evalTo hel2 (g1.1.trans hu) fun u2 g2 => ?_)
      rw [he0]
      exact Runs.pure (hfin u2 (g1.trans g2))
  | fault k l =>
    simp only [S1Out] at hout
    obtain ⟨hk, hl, ha, stage, gpc⟩ := hout
    have hne' : (fault.statuscode != Fault.Fault_None) = true := by rw [hk]; cases k <;> rfl
    simp only [hne', ↓reduceIte]
    exact Runs.regsQ (createFaulty_q va fault _) hu fun ad u2 f5 had =>
      ⟨.fault k l, up, evs,
        ⟨had ▸ hk, had ▸ hl, had ▸ (ha.trans hf.2.1), had ▸ stage, had ▸ (gpc.trans hf.2.2.2)⟩,
        hupd'.then_frame f5, hacc, hmemEv, haddr⟩

private theorem memAccesses_wrap_translation (tsi : TranslationStartInfo) (tei : AddressDescriptor)
    (evs : List Event) :
    memAccesses (([Event.translationStart tsi] ++ evs) ++ [Event.translationEnd tei]) =
      memAccesses evs := by
  simp [memAccesses]

private theorem extract_events_of_append {s u : State} {evs : List Event}
    (h : u.events.toList = s.events.toList ++ evs) :
    (u.events.extract s.events.size u.events.size).toList = evs := by
  rw [Array.toList_extract, h]
  have hs : s.events.size = s.events.toList.length := rfl
  have hu : u.events.size = (s.events.toList ++ evs).length := by
    rw [← Array.length_toList, h]
  rw [hs, hu, List.extract_eq_take_drop, List.length_append,
    Nat.add_sub_cancel_left, List.drop_left, List.take_length]

/-- **D1167 `CacheWalkUpdate` (Row 182)**: extract the exact memory change of the real
`AArch64_TranslateAddress` cache walk under `DcScope` into at most one optional `LeafUpdate`
(`u.mem = applyUpdate c.ee s.mem up`) directly from `DcScope` (with no `S3DcTranslate.Facts`
assumption), showing that the appended event delta `evs` logs the exact walk descriptor reads and
optional descriptor CAS read+write (`memAccesses evs = accessesOf R up`), and when `up = some lu`,
`lu.addr` lies in `R.reads` and both `(false, lu.addr, 8)` and `(true, lu.addr, 8)` appear in
`memAccesses evs`. -/
public theorem cache_walk_update_logged {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (I : DcScope s va acc c) (size : Int) :
    let R := translate c (memOf s) (accessOf acc true) va
    ∃ ad u, AArch64_TranslateAddress va acc true size s = .ok ad u ∧
      ∃ o up evs, Agrees s va acc c o ad ∧ u.regs = s.regs ∧
        u.mem = applyUpdate c.ee s.mem up ∧ u.tags = s.tags ∧
        u.events.toList = s.events.toList ++ evs ∧
        (u.events.extract s.events.size u.events.size).toList = evs ∧
        memAccesses evs = accessesOf R up ∧
        DcEvidence c (memOf s) acc va o up ∧
        (∀ lu, up = some lu →
          lu.addr ∈ R.reads ∧
          (false, lu.addr, 8) ∈ memAccesses evs ∧
          (true, lu.addr, 8) ∈ memAccesses evs) := by
  obtain ⟨wp0, F⟩ := cfgAt_facts I.cfg
  have hcss : RegsFrameOk (CurrentSecurityState ()) s :=
    RegsFrameOk.ofEvalTo (EvalTo.ofDetH (css_det s) I.curSS rfl)
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  have hnv : (acc.acctype == AccessType.AccessType_NV2) = false := by
    rcases I.kind.2 with h | h | h <;> rw [h.1] <;> rfl
  have hb : (acc.acctype == AccessType.AccessType_IFETCH) = false := by
    rcases I.kind.2 with h | h | h <;> rw [h.1] <;> rfl
  have hrme : EvalTo (HaveRME ()) s false := EvalTo.ofDetH (rme_det _) F.rme rfl
  obtain ⟨⟨g, hg, hgq⟩, hh⟩ := I.debugQuiet
  have hgE := EvalTo.ofDetH (gde_det _) hg rfl
  have hhE := EvalTo.ofDetH (halt_det _) hh rfl
  have hRun : Runs (AArch64_TranslateAddress va acc true size) s (fun ad u =>
      let R := translate c (memOf s) (accessOf acc true) va
      ∃ o up evs, Agrees s va acc c o ad ∧ FrameUpd c.ee s u evs up ∧
        memAccesses evs = accessesOf R up ∧
        DcEvidence c (memOf s) acc va o up ∧
        (∀ lu, up = some lu → lu.addr ∈ R.reads)) := by
    unfold AArch64_TranslateAddress
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) rfl fun t1 f1 => ?_)
    simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.evalTo hreg f1.1 fun t2 f2 => ?_)
    refine Runs.bind (Runs.regsFrameOk (startInfo_ok s hcss c.regime F.v1 _ _ _ _)
      (f2.1.trans f1.1) fun tsi t3 f3 => ?_)
    refine Runs.bind (Runs.startT tsi fun t4 e4 => ?_)
    have e14 : FrameEv s t4 [Event.translationStart tsi] := by
      simpa only [List.nil_append] using (Frame.ev (f1.trans (f2.trans f3))).trans e4
    refine Runs.bind (Runs.mono (fullTranslate_cache_logged F I t4 e14.1 e14.2.1)
      fun r u hp => ?_)
    obtain ⟨o, up, evs, hout, hupd, hacc, hmemEv, haddr⟩ := hp
    have hupd' : FrameUpd c.ee s u ([Event.translationStart tsi] ++ evs) up :=
      FrameEv.then_upd e14 hupd
    have hu : u.regs = s.regs := hupd'.1
    cases o with
    | ok pa a nG gp =>
      simp only [FullOut] at hout
      obtain ⟨hn, hpa, hsp, hat⟩ := hout
      have hnf : IsFault r = false := by simp only [IsFault, hn]; rfl
      have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = true := by
        simp only [hnf, bne, hb]; rfl
      simp only [hc1, ↓reduceIte]
      refine Runs.bind (Runs.bind (Runs.regsQ (checkDebug_q va acc size hnv hgE hgq hhE) hu
        fun fd u1 g1 hfd => Runs.pure ?_))
      refine Runs.bind (Runs.bind (Runs.evalTo hrme (g1.1.trans hu) fun u2 g2 => ?_))
      simp only [Bool.false_and, pure_bind, Bool.false_eq_true, ↓reduceIte]
      refine Runs.pure ?_
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hb, Bool.and_false]
      refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans (g1.1.trans hu))
        fun u3 g3 => ?_)
      simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.endT _ fun u4 e4 => Runs.pure ?_)
      refine ⟨.ok pa a nG gp, up, _, ⟨zeroExtend_self va, hfd.1, hpa, hsp, hat⟩,
        (hupd'.then_frame (g1.trans (g2.trans g3))).then_ev e4, ?_, hacc, haddr⟩
      rw [memAccesses_wrap_translation]; exact hmemEv
    | fault k l =>
      simp only [FullOut] at hout
      obtain ⟨hk', hl, ha, stage, gpc⟩ := hout
      have hf : IsFault r = true := by simp only [IsFault, hk']; cases k <;> rfl
      have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = false := by
        simp only [hf]; rfl
      simp only [hc1, Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine Runs.bind (Runs.bind (Runs.evalTo hrme hu fun u2 g2 => ?_))
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Runs.pure ?_
      have hc2 : (!IsFault r && acc.acctype == AccessType.AccessType_IFETCH) = false := by
        simp only [hf]; rfl
      simp only [hc2, Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans hu) fun u3 g3 => ?_)
      simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.endT _ fun u4 e4 => Runs.pure ?_)
      refine ⟨.fault k l, up, _, ⟨zeroExtend_self va, hk', hl, ha⟩,
        (hupd'.then_frame (g2.trans g3)).then_ev e4, ?_, hacc, haddr⟩
      rw [memAccesses_wrap_translation]; exact hmemEv
  obtain ⟨ad, u, hrun, o, up, evs, hAg, hupd, hmemEv, hEv, haddr⟩ := hRun
  refine ⟨ad, u, hrun, o, up, evs, hAg, hupd.1, hupd.2.1, hupd.2.2.2.2.2.2,
    hupd.2.2.1, extract_events_of_append hupd.2.2.1, hmemEv, hEv, ?_⟩
  intro lu hlu
  refine ⟨haddr lu hlu, ?_, ?_⟩
  · rw [hmemEv, hlu]; simp [accessesOf]
  · rw [hmemEv, hlu]; simp [accessesOf]

end IsaWitness.ModelIface.Arch.Origins.CacheWalkLogged
