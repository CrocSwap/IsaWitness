/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.S1Top
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Alt
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageTail
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.Disch
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.AccTTE

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- With EPD set, the stage-1 walk faults (translation, level 0) before any descriptor read. -/
theorem s1walk_epd (c : Cfg) (wp : S1TTWParams) (regime : Regime) (accdesc : AccessDescriptor) (va :
    BitVec 64)
    (s0 s : State) (env : WalkEnv c wp regime s0) (PR : Permissions → TablePerms → Prop)
    (e1 : S1Env env accdesc va PR) (hs : s.regs = s0.regs) (hepd : c.epd = true) (f : FaultRecord) :
    Runs (AArch64_S1Walk f wp va regime accdesc 64) s (fun r t => Frame s t ∧
      r.1 = { f with statuscode := Fault.Fault_Translation, level := 0 }) := by
  rw [funext (Loop.WalkLoopBodies.s1_source f wp va regime accdesc 64)]
  refine Runs.run ?_
  simp only []
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t1 g1 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun b1 t2 g2 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t3 g3 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun al t4 g4 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t5 g5 =>
    RunsE.liftFrame (FrameOk.undefTLBC _) fun _ t6 g6 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t7 g7 =>
    RunsE.liftFrame (FrameOk.undefTLBR _) fun _ t8 g8 => ?_))
  have G8 : Frame s t8 := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans
      g8))))))
  have hs8 : t8.regs = s0.regs := by rw [G8.1, hs]
  refine RunsE.bind (RunsE.lift (Runs.regsVal e1.tlbOff hs8 ?_))
  simp only [Bool.false_eq_true, ite_false]
  refine RunsE.bind (RunsE.pure ?_)
  simp only [env.unp, ite_true]
  refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.regsRuns e1.epd hs8 fun ve t8e g8e hve =>
      RunsE.pure ?_)))
  subst hve
  simp only [hepd, show (BitVec.ofBool true == 1#1) = true from rfl, ite_true]
  refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ t9 g9 => ?_)
  refine RunsE.bind (RunsE.liftFrame FrameOk.unkTTW fun _ t10 g10 => ?_)
  refine RunsE.bind (RunsE.map _ (RunsE.liftFrame (FrameOk.unkBits 64) fun _ t11 g11 => ?_))
  exact RunsE.pure ⟨G8.trans (g8e.trans (g9.trans (g10.trans g11))), rfl⟩

theorem Runs.ofEvalTo {α : Type} {m : SailM α} {s0 t : State} {v : α} (h : EvalTo m s0 v) (ht :
    t.regs = s0.regs)
    {P : α → State → Prop} (k : ∀ u, Frame t u → P v u) : Runs m t P := by
  obtain ⟨u, hu, g⟩ := h t ht; exact ⟨v, u, hu, k u g⟩

theorem s1en_det (r : Regime) (hr : isV1Regime r = true) (a : AccessType) (s0 : State) :
    DetH (AArch64_S1Enabled r a) (AArch64_S1Enabled r a) s0 (fun x y => x = y) := by
  cases r <;> simp [isV1Regime] at hr <;> (unfold AArch64_S1Enabled; det_tac)

theorem FrameOk.undefAccD (l : ChoiceLabel) : FrameOk (undefined_AccessDescriptor l ()) := by
  unfold undefined_AccessDescriptor; frame_tac

theorem FrameOk.undefTLBL (l : ChoiceLabel) : FrameOk (undefined_TLBLine l ()) := by
  unfold undefined_TLBLine; frame_tac

theorem FrameUpd.then_frame {ee : Bool} {s t u : State} {e : List Event} {up : Option LeafUpdate}
    (h1 : FrameUpd ee s t e up) (h2 : Frame t u) : FrameUpd ee s u e up := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, by rw [c2, c1], d2.trans d1, e2.trans e1, f2.trans f1, g2.trans
      g1⟩

theorem ReadsLog.mem : ∀ (rs : List Nat) (evs : List Event), ReadsLog rs evs →
    memAccesses evs = rs.map (fun a => (false, a, 8))
  | [], [], _ => rfl
  | a :: rs, e :: es, ⟨⟨v, k, he⟩, h⟩ => by
    subst he
    have ih := ReadsLog.mem rs es h
    unfold memAccesses at ih ⊢
    simp only [List.filterMap_cons, List.map_cons, ih]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem memAccesses_append (a b : List Event) : memAccesses (a ++ b) = memAccesses a ++ memAccesses
    b := by
  simp [memAccesses, List.filterMap_append]

/-- With EPD set the loop's first walk faults; the loop throws that fault. -/
theorem s1loop_epd (H : L4Hyp s s0 va c wp0 w) {acc : AccessDescriptor} (I : InScope s va acc c)
    (hva : ∃ a, c.vaOutOfRange a va = false) (aligned : Bool) (hepd : c.epd = true)
    (da : AccessDescriptor) (dip : AddressDescriptor) (desc : BitVec 128) (f : FaultRecord) (md nd :
        BitVec 128)
    (b1 b2 : Bool) (ws : TTWState) (t : State) (ht : t.regs = s0.regs)
    {Pok : S1Tup → State → Prop} {Pth : FaultRecord × AddressDescriptor → State → Prop}
    (K : ∀ (ad : AddressDescriptor) (t' : State), Frame t t' →
      Pth ({ f with statuscode := Fault.Fault_Translation, level := 0 }, ad) t') :
    RunsE (ArmFull.sailUntilFuelM 1048576 Loop.StageLoopBodies.s1_loop0_condition (da, dip, desc, f,
        md, nd, b1, b2, ws)
      (Loop.StageLoopBodies.s1_loop0_body c.regime va aligned acc w (w.txsz.toNat : Int)
          (w.txsz.toNat : Int)))
      t Pok Pth := by
  have hd128 : (w.d128 == 1#1) = false := by rw [H.zero.1]; decide
  refine RunsE.untilStep 1048575 ?_
  simp only [Loop.StageLoopBodies.s1_loop0_body, Int.lt_irrefl, gt_iff_lt, decide_false,
      Bool.false_eq_true,
    ite_false, hd128]
  have E := s1walk_epd c w c.regime acc va s0 t (envOf H) permRel
    (mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure hva) ht hepd f
  refine RunsE.bind (RunsE.bind (RunsE.mono (RunsE.lift E) (fun r t1 hr => RunsE.pure ?_) (fun _ _
      h => h)))
  obtain ⟨g1, hr1⟩ := hr
  dsimp only
  rw [hr1]
  simp only [show (Fault.Fault_Translation != Fault.Fault_None) = true from rfl, ite_true]
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t2 g2 => RunsE.throw ?_))
  exact K ad t2 (g1.trans g2)

theorem leafBase_regs {acc : AccessDescriptor} {R : Result} {t s0 : State} (h : t.regs = s0.regs) :
    (leafBase acc R t).regs = (leafBase acc R s0).regs := by
  unfold leafBase; split
  · exact regsAt_regs h
  · exact h

theorem leafBase_mem (acc : AccessDescriptor) (R : Result) (t : State) : (leafBase acc R t).mem =
    t.mem := by
  unfold leafBase; split
  · exact regsAt_mem _ _ _
  · rfl

theorem leafBase_fields (acc : AccessDescriptor) (R : Result) (t : State) :
    (leafBase acc R t).events = t.events ∧ (leafBase acc R t).choiceState = t.choiceState ∧
      (leafBase acc R t).cycleCount = t.cycleCount ∧ (leafBase acc R t).sailOutput = t.sailOutput :=
          by
  unfold leafBase; split
  · unfold regsAt; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem FrameEv.leafBase {t u : State} {e : List Event} (h : FrameEv t u e) (acc : AccessDescriptor)
    (R : Result) :
    FrameEv (leafBase acc R t) (leafBase acc R u) e := by
  unfold Proof.leafBase; split
  · exact h.regsAt _ _
  · exact h

theorem CfgFacts.leafBase {s : State} {va : BitVec 64} {c : Cfg} {wp : S1TTWParams} (F : CfgFacts s
    va c wp)
    (acc : AccessDescriptor) (R : Result) : CfgFacts (leafBase acc R s) va c wp := by
  unfold Proof.leafBase; split
  · unfold regsAt; split
    · exact F.igp _
    · exact F
  · exact F

theorem _root_.IsaWitness.Std.Translate.InScope.leafBase {s : State} {va : BitVec 64} {acc :
    AccessDescriptor} {c : Cfg} (I : InScope s va acc c)
    (R : Result) : InScope (leafBase acc R s) va acc c := by
  unfold Proof.leafBase; split
  · exact I.regsAt _
  · exact I

theorem S1Post.early {s : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {c :
    Cfg}
    {f : FaultRecord} {t u : State} (hpre : (c.epd || c.vaOutOfRange (accessOf acc aligned) va ||
        c.e0pd) = true)
    (g : Frame t u) (r : FaultRecord × AddressDescriptor) (h1 : r.1.statuscode =
        Fault.Fault_Translation)
    (h2 : r.1.level = 0) (h3 : r.1.access = f.access)
    (stage : r.1.secondstage = false) (gpc : r.1.gpcf.gpf = f.gpcf.gpf) :
    S1Post s va acc aligned c f t r u := by
  refine ⟨⟨.fault .translation 0, none⟩, ?_, [], ?_, ?_, ?_⟩
  · simp only [translate, hpre, ite_true, List.mem_singleton]
  · simp only [S1Out]; exact ⟨h1, by rw [h2]; rfl, h3, stage, gpc⟩
  · simp only [leafBase, translate, hpre, ite_true]; exact g.ev.upd_none
  · simp only [translate, hpre, ite_true, accessesOf, List.map_nil, List.append_nil]; rfl

theorem S1Post.walkErr {s : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {c :
    Cfg}
    {f : FaultRecord} {t u : State} {evs : List Event} {k : FaultKind} {l : Nat}
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc aligned) va || c.e0pd) = false)
    (hw : (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).2 = .error (k, l))
    (g : FrameEv t u evs) (hl : ReadsLog (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1
        evs)
    (r : FaultRecord × AddressDescriptor) (h1 : r.1.statuscode = k.code) (h2 : r.1.level = (l :
        Int))
    (h3 : r.1.access = f.access)
    (stage : r.1.secondstage = false) (gpc : r.1.gpcf.gpf = f.gpcf.gpf) :
    S1Post s va acc aligned c f t r u := by
  have hr := ReadsLog.mem _ _ hl
  generalize hW : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = W at hw hr
  obtain ⟨rs, wr⟩ := W
  simp only at hw hr
  subst hw
  refine ⟨⟨.fault k l, none⟩, ?_, evs, ?_, ?_, ?_⟩
  · simp only [translate, hpre, hW, Bool.false_eq_true, ite_false, List.mem_singleton]
  · simp only [S1Out]; exact ⟨h1, h2, h3, stage, gpc⟩
  · simp only [leafBase, translate, hpre, hW, Bool.false_eq_true, ite_false]; exact g.upd_none
  · simp only [translate, hpre, hW, Bool.false_eq_true, ite_false, accessesOf, List.append_nil, hr]

theorem FrameOk.undefTTWS (l : ChoiceLabel) : FrameOk (undefined_TTWState l ()) := by
  unfold undefined_TTWState; frame_tac

/-- Stage 1 of a data access or an instruction fetch: `AArch64_S1Translate` realises one of the
spec's
alternatives. -/
theorem s1translate {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams}
    (F : CfgFacts s va c wp0) (hs0 : s.regs = s0.regs) {acc : AccessDescriptor} (I : InScope s va
        acc c)
    (hk : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_IFETCH ∨
    acc.acctype = AccessType.AccessType_ASIMD) (aligned : Bool)
    (f : FaultRecord) (hf : f.statuscode = Fault.Fault_None) (t : State) (ht : t.regs = s0.regs) (hm
        : t.mem = s.mem) :
    Runs (AArch64_S1Translate f c.regime va aligned acc) t (S1Post s va acc aligned c f t) := by
  rw [funext (Loop.StageLoopBodies.s1_source f c.regime va aligned acc)]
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
  rw [txsz_clamp w mn mx h3 h4, H.vaOOR acc aligned, H.e0pd, I.el0]
  simp only [beq_self_eq_true, Bool.true_and]
  have G13 : Frame t t13 := G8.trans (g9.trans (g10.trans (g11.trans (g12.trans g13))))
  by_cases hv : c.vaOutOfRange (accessOf acc aligned) va = true
  · simp only [hv, ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
    exact S1Post.early (by simp [hv]) (G13.trans g14) _ rfl rfl rfl rfl rfl
  simp only [hv, Bool.false_eq_true, ite_false]
  by_cases he : c.e0pd = true
  · simp only [he, ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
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
  simp only [pure_bind, hnf, hff, Bool.false_and, Bool.and_false, Bool.or_false]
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
      (g19.trans
    (g20.trans (g21.trans (g22.trans g23)))))))))
  have hsL : t23.regs = s0.regs := by rw [GL.1, ht]
  have hmL : t23.mem = s.mem := by rw [GL.2.1, hm]
  have hmo : memOf t23 = memOf s := by unfold memOf; rw [hmL]
  rw [s1_body_clamp c.regime va aligned acc w mn mx h3 h4]
  have hvf : c.vaOutOfRange (accessOf acc aligned) va = false := Bool.eq_false_iff.mpr hv
  have hef : c.e0pd = false := Bool.eq_false_iff.mpr he
  by_cases hepd : c.epd = true
  · refine RunsE.bind (s1loop_epd H I ⟨_, hvf⟩ aligned hepd _ _ _ _ _ _ _ _ _ t23 hsL fun ad t' g =>
      ?_)
    exact S1Post.early (by simp [hepd]) (GL.trans g) _ rfl rfl rfl rfl rfl
  have hepf : c.epd = false := Bool.eq_false_iff.mpr hepd
  have hpre : (c.epd || c.vaOutOfRange (accessOf acc aligned) va || c.e0pd) = false := by
      simp [hepf, hvf, hef]
  have hpreT : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false := by
    rw [← vaOOR_aligned c acc aligned]; exact hpre
  refine RunsE.bind (s1loop H I hk aligned hpreT _ _ _ _ _ _ _ _ _ (by exact hf) t23 hsL hmL ?_
    (fun H' => accTTE_ok H' acc) ?_)
  · intro k l t' evs ad hw hfe hl
    rw [hmo] at hw hl
    exact S1Post.walkErr hpre hw (by simpa using GL.ev.trans hfe) hl _ (faultCode_eq k) rfl rfl rfl
        rfl
  · intro x u hx
    obtain ⟨lvl, a, d, tp, p, f2, af, db, evs, cas, hw, hlog, hleaf, hpr, hf2, hfault, hflags, hfu,
        hcas⟩ := hx
    rw [hmo] at hw hlog
    obtain ⟨da', ipa', dsc', f2', md', nd', a64', al2', ws'⟩ := x
    simp only at hf2 hleaf
    subst hf2
    have hsu : u.regs = (regsAt acc d s0).regs := hfu.1.trans (regsAt_regs hsL)
    have E : S1Env (envOf H) acc va permRel := mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure
        ⟨_, hvf⟩
    have prem : f2'.statuscode = Fault.Fault_None →
        (lvl = 3 ∨ c.blockOK lvl = true) ∧ ws'.level = (lvl : Int) ∧
        ws'.baseaddress.address.toNat = c.leafBase lvl d.toNat ∧ ws'.baseaddress.paspace =
            PASpace.PAS_NonSecure ∧
        (ws'.contiguous == 1#1) = c.contiguous lvl d.toNat ∧
        (let attrs := c.attrs (accessOf acc aligned) d.toNat
         maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws'.memattrs) := fun _ =>
      ⟨hleaf.leaf, hleaf.level, hleaf.base, hleaf.pas, by
          rw [hleaf.contiguous]; exact E.cbVal d lvl,
        leaf_maRel H acc aligned d ws'.memattrs hleaf.memattrs⟩
    refine RunsE.mono (s1Tail_ok (H.regsAt acc d) acc (I.regsAt d) aligned lvl d ws' da' ipa' dsc'
        f2' md' nd' a64' al2' prem u hsu)
      (fun r u' hr => ?_) (fun _ _ h => h.elim)
    obtain ⟨g', hr1, hrA⟩ := hr
    obtain ⟨hreads, hleafR, alt, halt, hupd, hout⟩ :=
      leaf_alt c (memOf s) acc hk aligned va _ (by exact hf) hpre lvl a d tp hw f2' af db hfault
          hflags
    refine ⟨alt, halt, [] ++ (evs ++ cas), ?_, ?_, ?_⟩
    · obtain ⟨o, up⟩ := alt
      cases o with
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
          by_cases alignedFault : alignFault c acc aligned d = true
          · rw [if_pos alignedFault] at hfault
            have sourceEq := hfault.2 (by rfl)
            rw [sourceEq]
            exact ⟨rfl, rfl⟩
          · rw [if_neg alignedFault] at hfault
            have hp := hfault.1 (by change (f.statuscode == Fault.Fault_None) = true; rw [hf]; rfl)
            exact ⟨hp.2.2.1, hp.2.2.2.1⟩
        exact ⟨h1, h2, h3, fields.1, fields.2⟩
    · rw [hupd]
      simp only [leafBase, hleafR]
      exact ((GL.ev.regsAt acc d).then_upd hfu).then_frame g'
    · rw [hupd, List.nil_append, memAccesses_append, ReadsLog.mem _ _ hlog, hcas, ← hreads]
      cases leafUpdate a d af db <;> rfl

end IsaWitness.Std.Translate.Proof
