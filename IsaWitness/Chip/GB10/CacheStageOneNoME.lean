/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheWalkLoopNoME
public import IsaWitness.Chip.GB10.CacheStageOneTailNoME
import all IsaWitness.Std.Arch.Translate.Internal.L2.S1Top
import all IsaWitness.Std.Arch.Translate.Internal.L2.Loop

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
set_option Elab.async false

variable {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}

private theorem cacheLoop_epd (H : L4Hyp s s0 va c wp0 w) {acc : AccessDescriptor} (ns : acc.ss = .SS_NonSecure)
    (hva : ∃ a, c.vaOutOfRange a va = false) (aligned : Bool) (hepd : c.epd = true)
    (da : AccessDescriptor) (dip : AddressDescriptor) (desc : BitVec 128) (f : FaultRecord) (md nd : BitVec 128)
    (b1 b2 : Bool) (ws : TTWState) (t : State) (ht : t.regs = s0.regs)
    {Pok : S1Tup → State → Prop} {Pth : FaultRecord × AddressDescriptor → State → Prop}
    (K : ∀ (ad : AddressDescriptor) (t' : State), Frame t t' →
      Pth ({ f with statuscode := Fault.Fault_Translation, level := 0 }, ad) t') :
    RunsE (ArmFull.sailUntilFuelM 1048576 Loop.StageLoopBodies.s1_loop0_condition (da, dip, desc, f, md, nd, b1, b2, ws)
      (Loop.StageLoopBodies.s1_loop0_body c.regime va aligned acc w (w.txsz.toNat : Int) (w.txsz.toNat : Int)))
      t Pok Pth := by
  have hd128 : (w.d128 == 1#1) = false := by rw [H.zero.1]; decide
  refine RunsE.untilStep 1048575 ?_
  simp only [Loop.StageLoopBodies.s1_loop0_body, Int.lt_irrefl, gt_iff_lt, decide_false, Bool.false_eq_true,
    ite_false, hd128]
  have E := s1walk_epd c w c.regime acc va s0 t (envOf H) permRel
    (mkS1Env H maRel _ (opRel c) (opOk H) acc ns hva) ht hepd f
  refine RunsE.bind (RunsE.bind (RunsE.mono (RunsE.lift E) (fun r t1 hr => RunsE.pure ?_) (fun _ _ h => h)))
  obtain ⟨g1, hr1⟩ := hr
  dsimp only
  rw [hr1]
  simp only [show (Fault.Fault_Translation != Fault.Fault_None) = true from rfl, ite_true]
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t2 g2 => RunsE.throw ?_))
  exact K ad t2 (g1.trans g2)

/-- The actual stage-one translator is total for backed EL0 cache accesses
with TLB off and hardware access-flag updates on. -/
theorem backedCacheS1Translate {acc : AccessDescriptor}
    (F : CfgFacts s va c wp0) (hs0 : s.regs = s0.regs)
    (exec : s.regs.PSTATE.EL = EL0 ∧ s.regs.PSTATE.nRW = 0#1 ∧
      featureAt s.regs .FEAT_AA64EL0 = true ∧
      (featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
        featureAt s.regs .FEAT_AA32EL3 = false))
    (enabled : runVal (AArch64_S1Enabled c.regime acc.acctype) s = some true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (kind : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC ∨ acc.acctype = .AccessType_DCZero)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false)
    (cfgHA : c.ha = true)
    (backing : c.epd = false → ∀ a ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1, DescPresent s a)
    (aligned : Bool) (f : FaultRecord) (hf : f.statuscode = .Fault_None)
    (t : State) (ht : t.regs = s0.regs) (hm : t.mem = s.mem) :
    Runs (AArch64_S1Translate f c.regime va aligned acc) t (fun _ _ => True) := by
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
  have G8 : Frame t t8 := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8))))))
  have hs8 : t8.regs = s0.regs := by rw [G8.1, ht]
  have hen : EvalTo (AArch64_S1Enabled c.regime acc.acctype) s0 true :=
    EvalTo.ofDetH (s1en_det _ F.v1 _ s0) enabled hs0
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hen hs8 fun t9 g9 => ?_))
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hs9 : t9.regs = s0.regs := by rw [g9.1, hs8]
  rw [ns]
  obtain ⟨w, t10, hrun, g10, hw⟩ := wp_det F hs0 t9 hs9
  refine RunsE.bind (RunsE.lift ⟨w, t10, hrun, ?_⟩)
  have hd128 : w.d128 = 0#1 := by
    have hp := hw; simp only [wpProj, Prod.mk.injEq] at hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, p13, -⟩ := hp
    have zero := F.zero; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at zero
    rw [p13, zero.1]
  have H : L4Hyp s s0 va c wp0 w := ⟨F, hs0, hw, disch_ok _ F.v1 va t9 w t10 hrun hd128,
    by rw [← hs0]; exact exec⟩
  have hs10 : t10.regs = s0.regs := by rw [g10.1, hs9]
  obtain ⟨mn, mx, hmn, hmx, h3, h4⟩ := txsz_eval H
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hmn hs10 fun t11 g11 => ?_))
  have hs11 : t11.regs = s0.regs := by rw [g11.1, hs10]
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hmx hs11 fun t12 g12 => ?_))
  have hs12 : t12.regs = s0.regs := by rw [g12.1, hs11]
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo (txszFaults_eval H) hs12 fun t13 g13 => ?_))
  have hs13 : t13.regs = s0.regs := by rw [g13.1, hs12]
  simp only [Bool.false_eq_true, ite_false]
  rw [txsz_clamp w mn mx h3 h4, H.vaOOR acc aligned, H.e0pd, el]
  simp only [beq_self_eq_true, Bool.true_and]
  have G13 : Frame t t13 := G8.trans (g9.trans (g10.trans (g11.trans (g12.trans g13))))
  by_cases hv : c.vaOutOfRange (accessOf acc aligned) va = true
  · simp only [hv, ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
    exact True.intro
  simp only [hv, Bool.false_eq_true, ite_false]
  by_cases he : c.e0pd = true
  · simp only [he, ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
    exact True.intro
  simp only [he, Bool.false_eq_true, ite_false]
  have htme : ∀ u : State, HaveTME () u = .ok (featureAt u.regs .FEAT_TME) u := fun u => by
    unfold HaveTME; exact Exception.isFeatureImplemented_run _ _
  have hsve : ∀ u : State, HaveSVE () u = .ok (featureAt u.regs .FEAT_SVE) u := fun u => by
    unfold HaveSVE; exact Exception.isFeatureImplemented_run _ _
  obtain ⟨htr, hnf, hff, noLs64⟩ := plain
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
  have GL : Frame t t23 := G13.trans (g14.trans (g15.trans (g16.trans (g17.trans (g18.trans (g19.trans
    (g20.trans (g21.trans (g22.trans g23)))))))))
  have hsL : t23.regs = s0.regs := by rw [GL.1, ht]
  have hmL : t23.mem = s.mem := by rw [GL.2.1, hm]
  have hmo : memOf t23 = memOf s := by unfold memOf; rw [hmL]
  rw [s1_body_clamp c.regime va aligned acc w mn mx h3 h4]
  have hvf : c.vaOutOfRange (accessOf acc aligned) va = false := Bool.eq_false_iff.mpr hv
  by_cases epdOn : c.epd = true
  · refine RunsE.bind (cacheLoop_epd H ns ⟨_, hvf⟩ aligned epdOn _ _ _ _ _ _ _ _ _ t23 hsL ?_)
    exact fun _ _ _ => True.intro
  have epd := Bool.eq_false_iff.mpr epdOn
  have ha : w.ha = 1#1 := by exact beq_iff_eq.mp (H.fields.2.2.2.symm.trans cfgHA)
  have backed : ∀ a ∈ (c.walkFrom (memOf t23) va 4 c.startLevel c.tableBase0 {}).1, DescPresent t23 a := by
    intro a present
    rw [hmo] at present
    have p := backing epd a present
    unfold DescPresent at p ⊢
    simpa only [hmL] using p
  refine RunsE.bind (RunsE.mono (backedCacheLoop H acc aligned el ns kind ⟨_, hvf⟩ epd ha hsL
      backed _ _ _ _ _ _ _ _ _ hf) (fun x u result => ?_) (fun _ _ _ => True.intro))
  obtain ⟨same, lvl, d, leaf⟩ := result
  obtain ⟨da', ipa', desc', checked, md', nd', b1', b2', ws'⟩ := x
  have E : S1Env (envOf H) acc va permRel := mkS1Env H maRel _ (opRel c) (opOk H) acc ns ⟨_, hvf⟩
  refine RunsE.mono (cacheS1Tail_runs H acc noLs64 lvl d ws' da' ipa' desc' checked md' nd' b1' b2'
    (same.trans hsL)
    (fun _ => ⟨leaf.leaf, leaf.level, leaf.base, leaf.pas, by rw [leaf.contiguous]; exact E.cbVal d lvl⟩)) (fun _ _ pass => pass) (fun _ _ fail => fail.elim)

end IsaWitness.Chip.GB10.CacheMaintenance
end
