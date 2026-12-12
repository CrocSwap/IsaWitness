/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.Arch.Exception.Feat
public import IsaWitness.Std.Arch.Fetch.SveFetchTransport
import all IsaWitness.Std.Arch.Translate.Internal.L2.SveS1Top
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFull
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Arch.Translate.Internal.L2.S1Top
import all IsaWitness.Std.Arch.Translate.Defs.L2.S1Top

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

/-- V2 byte translation preserves the access direction through a failed walk.
Adapted from the scalar load argument in Cycle/Kit/Pilot/Defs/Ldr. -/

public theorem sve_walk_fault_write
    {s cut u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg} {ad : AddressDescriptor}
    (scope : InScopeV2 s va acc c) (frame : Frame s cut)
    (hWalkFault : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = true ∨
      ∃ k l, (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).2 = .error (k, l))
    (hRun : AArch64_TranslateAddress va acc true 1 cut = .ok ad u) :
    ad.fault.write = (!acc.read && acc.write) := by
  have scopeCut := inScope_same_regs_memV2 scope frame.1 frame.2.1
  have hMemEq : memOf cut = memOf s := by unfold memOf; rw [frame.2.1]
  have hWF : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = true ∨
      ∃ k l, (c.walkFrom (memOf cut) va 4 c.startLevel c.tableBase0 {}).2 = .error (k, l) := by
    rwa [hMemEq]
  have hk := scopeCut.kind
  have hInv : Runs (AArch64_TranslateAddress va acc true 1) cut (fun res _ => res.fault.write = (!acc.read && acc.write)) := by
    obtain ⟨wp0, F⟩ := cfgAt_facts scopeCut.cfg
    have hcss : RegsFrameOk (CurrentSecurityState ()) cut :=
      RegsFrameOk.ofEvalTo (EvalTo.ofDetH (css_det cut) scopeCut.curSS rfl)
    have hreg : EvalTo (TranslationRegime acc.el) cut c.regime := by
      rw [scopeCut.el0]; exact EvalTo.ofDetH (regime0_det cut) F.regime rfl
    have hrme : EvalTo (HaveRME ()) cut false := EvalTo.ofDetH (rme_det cut) F.rme rfl
    unfold AArch64_TranslateAddress
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) rfl fun t1 f1 => ?_)
    simp only [scopeCut.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.evalTo hreg f1.1 fun t2 f2 => ?_)
    refine Runs.bind (Runs.regsFrameOk (startInfo_ok cut hcss c.regime F.v1 _ _ _ _) (f2.1.trans f1.1) fun tsi t3 f3 => ?_)
    refine Runs.bind (Runs.startT tsi fun t4 e4 => ?_)
    have ht4 : t4.regs = cut.regs := e4.1.trans (f1.trans (f2.trans f3)).1
    have hm4_t : t4.mem = cut.mem := e4.2.1.trans (f1.trans (f2.trans f3)).2.1
    have hFull : Runs (AArch64_FullTranslate va acc true) t4
        (fun res st => IsFault res = true ∧ res.fault.write = (!acc.read && acc.write) ∧ st.regs = cut.regs) := by
      unfold AArch64_FullTranslate
      refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ u1 g1 => ?_)
      refine Runs.bind (Runs.evalTo hreg (g1.1.trans ht4) fun u2 g2 => ?_)
      have hNoF : RegsQ (NoFault__1 acc) cut (fun f => f.statuscode = .Fault_None ∧ f.write = (!acc.read && acc.write)) := by
        unfold NoFault__1
        refine RegsQ.bindF (RegsFrameOk.ofFrameOk (by frame_tac2)) (fun _ => ?_)
        refine RegsQ.bindQ (gpcNoFault_q cut) (fun _ _ => ?_)
        exact RegsQ.pure ⟨rfl, rfl⟩
      refine Runs.bind (Runs.regsQ hNoF (g2.1.trans (g1.1.trans ht4)) fun f u3 g3 hf => ?_)
      refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ u4 g4 => ?_)
      have hu4 : u4.regs = cut.regs := (g1.trans (g2.trans (g3.trans g4))).1.trans ht4
      have hm4 : u4.mem = cut.mem := (g1.trans (g2.trans (g3.trans g4))).2.1.trans hm4_t
      have hS1 : Runs (AArch64_S1Translate f c.regime va true acc) u4
          (fun r st => (r.1.statuscode != .Fault_None) = true ∧ r.1.write = (!acc.read && acc.write) ∧ st.regs = cut.regs) := by
        rw [funext (Loop.StageLoopBodies.s1_source f c.regime va true acc)]
        refine Runs.run ?_
        simp only []
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a1 b1 =>
          RunsE.liftFrame (FrameOk.undefAccD _) fun da a2 b2 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a3 b3 =>
          RunsE.liftFrame (FrameOk.undefBool _) fun bl1 a4 b4 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a5 b5 =>
          RunsE.liftFrame (FrameOk.undefBool _) fun bl2 a6 b6 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a7 b7 =>
          RunsE.liftFrame (FrameOk.undefTLBL _) fun _ a8 b8 => ?_))
        have B8 : Frame u4 a8 := b1.trans (b2.trans (b3.trans (b4.trans (b5.trans (b6.trans (b7.trans b8))))))
        have ha8 : a8.regs = cut.regs := B8.1.trans hu4
        have hen : EvalTo (AArch64_S1Enabled c.regime acc.acctype) cut true :=
          EvalTo.ofDetH (s1en_det _ F.v1 _ cut) scopeCut.s1on rfl
        refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hen ha8 fun a9 b9 => ?_))
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have ha9 : a9.regs = cut.regs := b9.1.trans ha8
        rw [scopeCut.nonsecure]
        obtain ⟨w, a10, hwpRun, b10, hw⟩ := wp_det F rfl a9 ha9
        refine RunsE.bind (RunsE.lift ⟨w, a10, hwpRun, ?_⟩)
        have hd128 : w.d128 = 0#1 := by
          have hp := hw; simp only [wpProj, Prod.mk.injEq] at hp
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, p13, -⟩ := hp
          have zero := F.zero; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at zero
          rw [p13, zero.1]
        have H : L4Hyp cut cut va c wp0 w := ⟨F, rfl, hw, disch_ok _ F.v1 va a9 w a10 hwpRun hd128,
          ⟨scopeCut.execEL0, scopeCut.aarch64, scopeCut.aa64el0, scopeCut.noA32⟩⟩
        have ha10 : a10.regs = cut.regs := b10.1.trans ha9
        obtain ⟨mn, mx, hmn, hmx, h3, h4⟩ := txsz_eval H
        refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hmn ha10 fun a11 b11 => ?_))
        have ha11 : a11.regs = cut.regs := b11.1.trans ha10
        refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hmx ha11 fun a12 b12 => ?_))
        have ha12 : a12.regs = cut.regs := b12.1.trans ha11
        refine RunsE.bind (RunsE.lift (Runs.ofEvalTo (txszFaults_eval H) ha12 fun a13 b13 => ?_))
        have ha13 : a13.regs = cut.regs := b13.1.trans ha12
        simp only [Bool.false_eq_true, ite_false]
        rw [txsz_clamp w mn mx h3 h4, H.vaOOR acc true, H.e0pd, scopeCut.el0]
        simp only [beq_self_eq_true, Bool.true_and]
        by_cases hv : c.vaOutOfRange (accessOf acc true) va = true
        · simp only [hv, ite_true]
          refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad0 a14 b14 => RunsE.pure ?_)
          exact ⟨rfl, hf.2, b14.1.trans ha13⟩
        simp only [hv, Bool.false_eq_true, ite_false]
        by_cases he : c.e0pd = true
        · simp only [he, ite_true]
          refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad0 a14 b14 => RunsE.pure ?_)
          exact ⟨rfl, hf.2, b14.1.trans ha13⟩
        simp only [he, Bool.false_eq_true, ite_false]
        have htme : ∀ st : State, HaveTME () st = .ok (featureAt st.regs .FEAT_TME) st := fun st => by
          unfold HaveTME; exact IsaWitness.Std.Exception.isFeatureImplemented_run _ _
        have hsve : ∀ st : State, HaveSVE () st = .ok (featureAt st.regs .FEAT_SVE) st := fun st => by
          unfold HaveSVE; exact IsaWitness.Std.Exception.isFeatureImplemented_run _ _
        obtain ⟨htr, hnf, hff, -⟩ := scopeCut.plain
        refine RunsE.bind (RunsE.bind (RunsE.lift ⟨_, a13, htme a13, ?_⟩))
        dsimp only; simp only [pure_bind, htr, Bool.and_false]
        refine RunsE.pure ?_; simp only [Bool.false_eq_true, ite_false]
        refine RunsE.bind (RunsE.bind (RunsE.lift ⟨_, a13, hsve a13, ?_⟩))
        dsimp only; simp only [hnf, hff, Bool.false_and, Bool.and_false, Bool.or_false]
        refine RunsE.pure ?_; simp only [Bool.false_eq_true, ite_false]
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a14 b14 =>
          RunsE.liftFrame (FrameOk.undefAD _) fun dip a15 b15 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a16 b16 =>
          RunsE.liftFrame (FrameOk.undefTTWS _) fun ws a17 b17 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a18 b18 =>
          RunsE.liftFrame (FrameOk.undefBvAt _ _) fun desc a19 b19 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a20 b20 =>
          RunsE.liftFrame (FrameOk.undefBvAt _ _) fun nd a21 b21 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a22 b22 =>
          RunsE.liftFrame (FrameOk.undefBvAt _ _) fun md a23 b23 => ?_))
        have B23 : Frame u4 a23 := B8.trans (b9.trans (b10.trans (b11.trans (b12.trans (b13.trans
          (b14.trans (b15.trans (b16.trans (b17.trans (b18.trans (b19.trans (b20.trans (b21.trans (b22.trans b23))))))))))))))
        have ha23 : a23.regs = cut.regs := B23.1.trans hu4
        have hm23 : a23.mem = cut.mem := B23.2.1.trans hm4
        rw [s1_body_clamp c.regime va true acc w mn mx h3 h4]
        have hvf : c.vaOutOfRange (accessOf acc true) va = false := Bool.eq_false_iff.mpr hv
        have hef : c.e0pd = false := Bool.eq_false_iff.mpr he
        by_cases hepd : c.epd = true
        · refine RunsE.bind (s1loop_epdV2 H scopeCut ⟨_, hvf⟩ true hepd _ _ _ _ _ _ _ _ _ a23 ha23 fun _ _ hfr => ?_)
          exact ⟨rfl, hf.2, hfr.1.trans ha23⟩
        · have hepf : c.epd = false := Bool.eq_false_iff.mpr hepd
          have hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false := by
            simp [hepf, hvf, hef]
          rcases hWF with hpreT | ⟨k0, l0, hErr⟩
          · rw [hpre] at hpreT; cases hpreT
          · refine RunsE.bind (RunsE.mono
              (s1loopV2 H scopeCut hk true hpre _ _ _ _ _ _ _ _ _ (by exact hf.1) a23 ha23 hm23
                (Pok := fun _ _ => False)
                (Pth := fun r st => (r.1.statuscode != .Fault_None) = true ∧ r.1.write = (!acc.read && acc.write) ∧ st.regs = cut.regs)
                (fun k _ _ _ _ _ hfr _ => ⟨by cases k <;> rfl, hf.2, hfr.1.trans ha23⟩)
                (fun H' => accTTE_ok H' acc)
                (fun _ _ hx => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, hw, _⟩ := hx
                  have hma : memOf a23 = memOf cut := by unfold memOf; rw [hm23]
                  rw [hma, hErr] at hw; cases hw))
              (fun _ _ h => False.elim h) (fun _ _ h => h))
      refine Runs.bind (Runs.mono hS1 fun r u5 hr => ?_)
      simp only [hr.1, ite_true]
      obtain ⟨res, u6, hcf, g6, hres⟩ := createFaulty_q va r.1 cut u5 hr.2.2
      exact ⟨res, u6, hcf, by rw [IsFault, hres]; exact hr.1, by rw [hres]; exact hr.2.1, g6.1.trans hr.2.2⟩
    refine Runs.bind (Runs.mono hFull fun res u5 hres => ?_)
    have hnotF : (!IsFault res) = false := by rw [hres.1]; rfl
    simp only [hnotF, Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
    refine Runs.bind (Runs.bind (Runs.evalTo hrme hres.2.2 fun u6 g6 => ?_))
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    refine Runs.pure ?_
    simp only [Bool.false_eq_true, ite_false, pure_bind, hnotF, Bool.false_and]
    have hu6 : u6.regs = cut.regs := g6.1.trans hres.2.2
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) hu6 fun u7 g7 => ?_)
    simp only [scopeCut.noSPE, Bool.false_and, Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.endT _ fun u8 _ => ?_)
    exact Runs.pure hres.2.1
  obtain ⟨ad', u', hRun', hW⟩ := hInv
  rw [hRun] at hRun'
  injection hRun' with hAdEq _
  subst hAdEq
  exact hW

end IsaWitness.Chip.GB10
