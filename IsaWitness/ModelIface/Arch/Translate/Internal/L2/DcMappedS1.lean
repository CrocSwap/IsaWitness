module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsFault
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcMappedLoop
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcMappedLoop
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.S1Top
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.S1Top

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem mapped_s1 (perm : StMappedPerms) (align : StDcAlignment)
    {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams}
    (F : CfgFacts s va c wp0) (hs0 : s.regs = s0.regs) {acc : AccessDescriptor} (I : DcScope s va
        acc c)
    {pa : Nat} (M : DcMapped c (memOf s) (accessOf acc true) va pa)
    (f : FaultRecord) (hf : f.statuscode = Fault.Fault_None) (t : State) (ht : t.regs = s0.regs) (hm
        : t.mem = s.mem) :
    Runs (AArch64_S1Translate f c.regime va true acc) t (fun r u =>
      ∃ ats ng gp, S1Out s va acc c f (.ok pa ats ng gp) r ∧ u.regs = s0.regs) := by
  obtain ⟨hpre, lv, addr, desc, tab, walked, rd, wr, dev, out⟩ := M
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
  have early := hpre
  simp only [Bool.or_eq_false_iff] at early
  have hvf := early.1.2
  simp only [hvf, early.2, Bool.false_eq_true, ite_false]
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
    RunsE.liftFrame (FrameOk.undefBvAt _ _) fun scratchD t19 g19 => ?_))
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
  rw [s1_body_clamp c.regime va true acc w mn mx h3 h4]
  refine RunsE.bind (mapped_loop perm align H I hpre _ _ _ _ _ _ _ _ _ (by exact hf) t23 hsL hmL ?_
    (fun H' => accTTE_ok H' acc) ?_)
  · intro k l t' evs ad hw hfe hl
    rw [hmo] at hw hl
    rw [walked] at hw
    contradiction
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
        (let attrs := c.attrs (accessOf acc true) d.toNat
         maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws'.memattrs) := fun _ =>
      ⟨hleaf.leaf, hleaf.level, hleaf.base, hleaf.pas, by
          rw [hleaf.contiguous]; exact E.cbVal d lvl,
        leaf_maRel H acc true d ws'.memattrs hleaf.memattrs⟩
    refine RunsE.mono (dc_s1Tail_ok (H.regsAt acc d) acc I.plain.2.2.2.1 true lvl d ws' da' ipa'
        dsc' f2' md' nd' a64' al2' prem u hsu)
      (fun r u' hr => ?_) (fun _ _ h => h.elim)
    obtain ⟨g', hr1, hrA⟩ := hr
    rw [walked] at hw
    cases hw
    have hal : dcAlignFault c acc desc = false := by simp [dcAlignFault, dev]
    simp only [hal, Bool.false_eq_true, ite_false] at hfault
    have hs2 : f2'.statuscode = Fault.Fault_None := by
      rw [hfault.1 (by change (f.statuscode == Fault.Fault_None) = true; rw [hf]; rfl) rd wr]
      exact hf
    subst pa
    refine ⟨c.attrs (accessOf acc true) desc.toNat,desc.getLsbD 11,desc.getLsbD 50,⟨by
        rw [hr1]; exact hs2, ?_⟩, ?_⟩
    · exact (Agrees_regsAt acc desc s va c _ _).1 (hrA hs2)
    · simpa only [regsAt, I.kind.nonfetch, Bool.false_eq_true, ite_false] using g'.1.trans hsu

end IsaWitness.Std.Translate.Proof
