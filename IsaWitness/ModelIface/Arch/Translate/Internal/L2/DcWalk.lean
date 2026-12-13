module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Translate.Defs.S1Walk
import IsaWitness.ModelIface.Arch.Translate.Defs.S1Walk
public import IsaWitness.ModelIface.Arch.Translate.Internal.Walk

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Loop.WalkLoopBodies

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/-- The pinned model generates access flag faults for cache operations. -/
theorem cache_af_choice : __IMPDEF_boolean "Generate access flag fault on IC/DC operations" = pure
    true := rfl
/-- Stage one with the original walk observation and no access-kind exclusion. -/
theorem s1walk_runs_cache (c : Cfg) (wp : S1TTWParams) (regime : Regime) (accdesc :
    AccessDescriptor) (va : BitVec 64)
    (s0 s : State) (env : WalkEnv c wp regime s0) (PR : Permissions → TablePerms → Prop)
    (hPR : ∀ p t (d : BitVec 64) p', PR p t → env.TP p d p' → PR p' (t.add d.toNat))
    (e1 : S1Env env accdesc va PR) (hs : s.regs = s0.regs) (hss : accdesc.ss =
        SecurityState.SS_NonSecure)
    (hepd : c.epd = false) (hSL : c.startLevel ≤ 3) (f : FaultRecord) (hf : f.statuscode =
        Fault.Fault_None)
    (hmem : ∀ a ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1, DescPresent s a) :
    Runs (AArch64_S1Walk f wp va regime accdesc 64) s (fun r t => ∃ evs, FrameEv s t evs ∧
      ReadsLog (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1 evs ∧
      WalkOut env PR f (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).2 r) := by
  rw [funext (s1_source f wp va regime accdesc 64)]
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
  have hs8e : t8e.regs = s0.regs := by rw [g8e.1, hs8]
  simp only [hepd, show (BitVec.ofBool false == 1#1) = false from rfl, Bool.false_eq_true,
      ite_false]
  refine RunsE.bind (RunsE.lift (Runs.regsRuns e1.initOk hs8e fun w tw gw hw => ?_))
  obtain ⟨hwl, hwb, hwp, hwd, hwpr⟩ := hw
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t9 g9 => RunsE.map _
    (RunsE.liftFrame (FrameOk.undefBvAt _ _) fun d0 t10 g10 => ?_)))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t11 g11 =>
    RunsE.liftFrame (FrameOk.undefAD _) fun wa0 t12 g12 => ?_))
  have G12 : Frame s t12 := G8.trans (g8e.trans (gw.trans (g9.trans (g10.trans (g11.trans g12)))))
  have hs12 : t12.regs = s0.regs := by rw [G12.1, hs]
  refine RunsE.bind (RunsE.lift (Runs.regsFrameOk e1.mecid hs12 fun mec t13 g13 => ?_))
  have hs13 : t13.regs = s0.regs := by rw [g13.1, hs12]
  refine RunsE.bind (RunsE.lift (Runs.regsRuns e1.dcache hs13 fun dc t13d g13d _ => ?_))
  have hs13d : t13d.regs = s0.regs := by rw [g13d.1, hs13]
  refine RunsE.bind (RunsE.mono (P := fun _ t' => Frame t13d t') ?_ (fun wa t14 g14 => ?_) (fun _ _
      h => h))
  · cases dc <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    · exact RunsE.bind (RunsE.lift (Runs.regsFrameOk e1.nc hs13d fun _ t' g => RunsE.pure g))
    · exact RunsE.pure (Frame.refl _)
  have hs14 : t14.regs = s0.regs := by rw [g14.1, hs13d]
  refine RunsE.bind (RunsE.mono (P := fun _ t' => Frame t14 t') ?_ (fun _ t15 g15 => ?_) (fun _ _
      h => h))
  · cases hr : (regime == Regime.Regime_EL10)
    · simp only [Bool.false_eq_true, ite_false, pure_bind]
      exact RunsE.pure (Frame.refl _)
    · simp only [ite_true]
      refine RunsE.bind (RunsE.lift (Runs.regsRuns (env.el2 hr) hs14 fun ve te ge hve => ?_))
      subst hve
      simp only [Bool.false_eq_true, ite_false, pure_bind]
      exact RunsE.pure ge
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t16 g16 =>
    RunsE.liftFrame (FrameOk.undefDT _) fun dt0 t17 g17 => ?_))
  have G17 : Frame s t17 := G12.trans (g13.trans (g13d.trans (g14.trans (g15.trans (g16.trans
      g17)))))
  have hs17 : t17.regs = s0.regs := by rw [G17.1, hs]
  refine RunsE.bind (RunsE.lift (Runs.regsRuns (e1.slOk w hwl hwb) hs17 fun sl tsl gsl hslv => ?_))
  have hsl : tsl.regs = s0.regs := by rw [gsl.1, hs17]
  rw [env.d128]
  refine RunsE.bind (RunsE.lift (Runs.regsRuns (env.oor sl.address) hsl fun ov to go hov => ?_))
  subst hov
  have G18 : Frame s to := G17.trans (gsl.trans go)
  have hs18 : to.regs = s0.regs := by rw [G18.1, hs]
  have hm18 : memOf to = memOf s := by unfold memOf; rw [G18.2.1]
  cases hoa : c.oaOutOfRange sl.address.toNat
  · simp only [Bool.false_eq_true, ite_false]
    have hwf := walkFrom_eq_pre c (memOf s) va 4 c.startLevel c.tableBase0 {}
    refine RunsE.bind (loop1_runs c wp regime accdesc va _ s0 env hss PR hPR _ _ 3 1048575 (by
        omega)
      c.startLevel c.tableBase0 {} to _ sl _ _ f _ false 0#2 _ w hs18 hSL (by omega) (Nat.le_refl _)
      hwl hwb hwp hwd hslv hoa hf hwpr ?_ ?_ ?_)
    · intro a ha
      rw [hm18] at ha
      have h := hmem a (by rw [hwf]; exact ha)
      unfold DescPresent at h ⊢; rw [G18.2.1]; exact h
    · intro kd l hr e t' evs F R he
      rw [hm18] at hr R
      refine ⟨evs, by have h := G18.ev.trans F; rwa [List.nil_append] at h, by rw [hwf]; exact R,
          ?_⟩
      rw [hwf, hr]; exact he
    · intro lvl a d tp hr t' evs F R al' fa' b' mro' skl' wa ns hfa' hwa hls hp
      rw [hm18] at hr R
      dsimp only
      have hst : t'.regs = s0.regs := by rw [F.1, hs18]
      have HW : ∀ r tE, Frame t' tE → WalkOut env PR f (leafCheck c va (lvl, a, d, tp)) r →
          ∃ evs, FrameEv s tE evs ∧ ReadsLog (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0
              {}).1 evs ∧
            WalkOut env PR f (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).2 r := by
        intro r tE g hW
        refine ⟨evs, ?_, by rw [hwf]; exact R, by rw [hwf, hr]; exact hW⟩
        have h := G18.ev.trans (F.trans g.ev); rwa [List.nil_append, List.append_nil] at h
      refine RunsE.bind (RunsE.lift (Runs.regsRuns (e1.stageOA lvl d ns hls) hst fun oa toa goa
          hoaV => ?_))
      have hsa : toa.regs = s0.regs := by rw [goa.1, hst]
      rw [hls.contiguous, hls.level]
      refine RunsE.bind (RunsE.mono (P := fun v t'' =>
          Frame toa t'' ∧ v = (c.contiguous lvl d.toNat &&
        (decide (granuleBits c.tgx + stride c.tgx * (3 - lvl) + contiguousLog c.tgx lvl > c.iaBits)
            &&
          c.contigFault))) ?_ (fun w63 t2 h2 => ?_) (fun _ _ h => h))
      · rw [e1.cbVal]; cases hcc : c.contiguous lvl d.toNat
        · simp only [Bool.false_eq_true, ite_false, Bool.false_and]; exact RunsE.pure ⟨Frame.refl _,
            rfl⟩
        · simp only [ite_true, Bool.true_and]
          exact RunsE.lift (Runs.regsRuns (e1.cbFault lvl hls.leaf ⟨_, hcc⟩) hsa fun v tt gt hv =>
              ⟨gt, hv⟩)
      obtain ⟨g2, rfl⟩ := h2
      have hs2 : t2.regs = s0.regs := by rw [g2.1, hsa]
      have eTr : (Fault.Fault_Translation != Fault.Fault_None) = true := rfl
      have eAS : (Fault.Fault_AddressSize != Fault.Fault_None) = true := rfl
      have eAF : (Fault.Fault_AccessFlag != Fault.Fault_None) = true := rfl
      have eNo : (Fault.Fault_None != Fault.Fault_None) = false := rfl
      have hfl : (decide ((lvl : Int) < ((FINAL_LEVEL : Nat) : Int))) = decide (lvl < 3) := by
        unfold FINAL_LEVEL; simp only [decide_eq_decide]; omega
      cases hcb : (c.contiguous lvl d.toNat &&
          (decide (granuleBits c.tgx + stride c.tgx * (3 - lvl) +
          contiguousLog c.tgx lvl > c.iaBits) && c.contigFault))
      · simp only [Bool.false_eq_true, ite_false]
        refine RunsE.bind (RunsE.bind (RunsE.mono (P := fun v t'' =>
            Frame t2 t'' ∧ v = (decide (lvl < 3) &&
          (d.getLsbD 16 && c.nTFault))) ?_ (fun w65 t3 h3 => ?_) (fun _ _ h => h)))
        · simp only [show (DescriptorType.DescriptorType_Leaf == DescriptorType.DescriptorType_Leaf)
            = true from rfl,
            Bool.true_and, hfl]
          cases decide (lvl < 3)
          · simp only [Bool.false_eq_true, ite_false, Bool.false_and]; exact RunsE.pure ⟨Frame.refl
              _, rfl⟩
          · simp only [ite_true, Bool.true_and]
            exact RunsE.lift (Runs.regsRuns (e1.nT d) hs2 fun v tt gt hv => ⟨gt, hv⟩)
        obtain ⟨g3, rfl⟩ := h3
        have hs3 : t3.regs = s0.regs := by rw [g3.1, hs2]
        cases hnt : (decide (lvl < 3) && (d.getLsbD 16 && c.nTFault))
        · simp only [Bool.false_eq_true, ite_false]
          refine RunsE.bind (RunsE.lift (Runs.assert rfl ?_))
          refine RunsE.bind (RunsE.lift (Runs.regsVal (by rw [hls.pas]; exact e1.amec d) hs3 ?_))
          simp only [Bool.false_eq_true, ite_false]
          refine RunsE.bind (RunsE.lift (Runs.regsRuns (env.oor oa.address) hs3 fun ov tq gq hov =>
              ?_))
          subst hov
          have hsq : tq.regs = s0.regs := by rw [gq.1, hs3]
          rw [hoaV]
          cases hoor : c.oaOutOfRange (c.outputAddr lvl (c.leafBase lvl d.toNat) d.toNat va)
          · simp only [Bool.false_eq_true, ite_false]
            rw [bit_access d 10 (by omega), e1.ha]
            have hb0 : ∀ b : Bool, (BitVec.ofBool b == 0#1) = !b := by intro b; cases b <;> rfl
            rw [hb0]
            refine RunsE.bind (RunsE.mono (P := fun v t'' =>
                Frame tq t'' ∧ v = (!d.getLsbD 10 && !c.ha)) ?_
              (fun w70 t4 h4 => ?_) (fun _ _ h => h))
            · cases (!d.getLsbD 10 && !c.ha)
              · simp only [Bool.false_eq_true, ite_false]; exact RunsE.pure ⟨Frame.refl _, rfl⟩
              · cases hdc : (accdesc.acctype == AccessType.AccessType_DC || accdesc.acctype ==
                  AccessType.AccessType_IC)
                · simp only [ite_true, Bool.false_eq_true, ite_false, pure_bind, Bool.not_false]
                  exact RunsE.pure ⟨Frame.refl _, rfl⟩
                · simp only [ite_true, cache_af_choice]
                  exact RunsE.pure ⟨Frame.refl _, rfl⟩
            obtain ⟨g4, rfl⟩ := h4
            have hs4 : t4.regs = s0.regs := by rw [g4.1, hsq]
            refine RunsE.pure ?_
            cases haf : (!d.getLsbD 10 && !c.ha)
            · simp only [Bool.false_eq_true, ite_false, hf, eNo]
              refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.regsVal e1.tlbOff hs4 ?_)))
              simp only [Bool.false_and, pure_bind]
              refine RunsE.pure ?_
              simp only [Bool.false_eq_true, ite_false]
              refine RunsE.pure ?_
              exact HW _ _ (goa.trans (g2.trans (g3.trans (gq.trans g4)))) (by
                rw [leafCheck_eq]; simp only [hcb, hnt, hoor, haf, Bool.false_eq_true, ite_false]
                exact ⟨by rw [hf], by rw [hwa, hfa'], rfl, hls, hp⟩)
            · simp only [ite_true]
              try dsimp only
              simp only [eAF, ite_true]
              refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ ta ga => RunsE.bind
                (RunsE.liftFrame FrameOk.unkTTW fun _ tb gb =>
                    RunsE.bind (RunsE.map _ (RunsE.liftFrame
                (FrameOk.unkBits 64) fun _ tc gc => RunsE.pure ?_))))
              exact HW _ _ (goa.trans (g2.trans (g3.trans (gq.trans (g4.trans (ga.trans (gb.trans
                  gc))))))) (by
                rw [leafCheck_eq]; simp only [hcb, hnt, hoor, haf, Bool.false_eq_true, ite_false,
                    ite_true]; rfl)
          · simp only [ite_true]
            refine RunsE.pure ?_
            try dsimp only
            simp only [eAS, ite_true]
            refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ ta ga => RunsE.bind
              (RunsE.liftFrame FrameOk.unkTTW fun _ tb gb =>
                  RunsE.bind (RunsE.map _ (RunsE.liftFrame
              (FrameOk.unkBits 64) fun _ tc gc => RunsE.pure ?_))))
            exact HW _ _ (goa.trans (g2.trans (g3.trans (gq.trans (ga.trans (gb.trans gc)))))) (by
                rw [leafCheck_eq]; simp only [hcb, hnt, hoor, Bool.false_eq_true, ite_false,
                ite_true]; rfl)
        · simp only [ite_true]
          refine RunsE.pure ?_
          try dsimp only
          simp only [eTr, ite_true]
          refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ ta ga => RunsE.bind
            (RunsE.liftFrame FrameOk.unkTTW fun _ tb gb => RunsE.bind (RunsE.map _ (RunsE.liftFrame
            (FrameOk.unkBits 64) fun _ tc gc => RunsE.pure ?_))))
          exact HW _ _ (goa.trans (g2.trans (g3.trans (ga.trans (gb.trans gc))))) (by
              rw [leafCheck_eq]; simp only [hcb, hnt, Bool.false_eq_true, ite_false, ite_true]; rfl)
      · simp only [ite_true, pure_bind]
        try dsimp only
        simp only [eTr, ite_true]
        refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ ta ga => RunsE.bind
          (RunsE.liftFrame FrameOk.unkTTW fun _ tb gb => RunsE.bind (RunsE.map _ (RunsE.liftFrame
          (FrameOk.unkBits 64) fun _ tc gc => RunsE.pure ?_))))
        exact HW _ _ (goa.trans (g2.trans (ga.trans (gb.trans gc)))) (by
            rw [leafCheck_eq]; simp only [hcb, ite_true]; rfl)
  · simp only [ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ u1 k1 => RunsE.bind
      (RunsE.liftFrame FrameOk.unkTTW fun _ u2 k2 => RunsE.bind (RunsE.map _ (RunsE.liftFrame
      (FrameOk.unkBits 64) fun _ u3 k3 => RunsE.pure ?_))))
    have hw : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = ([], .error (.addressSize,
        0)) := by
      simp only [Cfg.walkFrom, ← hslv, hoa, ite_true, beq_self_eq_true]
    rw [hw]
    exact ⟨[], (G18.trans (k1.trans (k2.trans k3))).ev, trivial, rfl⟩
variable {s : State} {va : BitVec 64} {c : Cfg}
theorem walk_present_of_descMem {acc : AccessDescriptor} (descMem : ∀ a ∈ (translate c (memOf s)
    (accessOf acc true) va).reads, ∀ i < 8,
      (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧ (a + i) >>> 16 ≠
          UART_BASE.toNat)
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false) (t : State) (hm :
        t.mem = s.mem) :
    ∀ a ∈ (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).1, DescPresent t a := by
  intro a ha
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  rw [hmo] at ha
  have hr : (translate c (memOf s) (accessOf acc true) va).reads =
      (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1 := by
    unfold translate; rw [hpre]; simp only [Bool.false_eq_true, ite_false]
    split <;> rfl
  have hd := descMem a (hr ▸ ha)
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · have := (hd 0 (by omega)).2.1; simpa using this
  · have := (hd 0 (by omega)).2.2; simpa using this
  · have := (hd i hi).1; rw [hm]; exact Option.isSome_iff_exists.mp this

end IsaWitness.Std.Translate.Proof
