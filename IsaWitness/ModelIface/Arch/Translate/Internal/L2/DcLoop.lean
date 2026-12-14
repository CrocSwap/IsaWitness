module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcWalk
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcTail
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Loop

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
set_option linter.unusedSectionVars false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

open IsaWitness.Std.Translate.Loop.StageLoopBodies
variable {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}

omit hMF in
def DcLeafOut (H : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (f : FaultRecord) (t : State)
    (x : S1Tup) (u : State) : Prop :=
  ∃ (lvl a : Nat) (d : BitVec 64) (tp : TablePerms) (p : Permissions) (f2 : FaultRecord) (af db :
      Bool)
    (evs cas : List Event),
    (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).2 = .ok (lvl, a, d, tp) ∧
    ReadsLog (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).1 evs ∧
    LeafState (envOf H) lvl d x.2.2.2.2.2.2.2.2 ∧ permRel p tp ∧ x.2.2.2.1 = f2 ∧
    (let fa : FaultRecord := if dcAlignFault c acc d = true then
        { f with statuscode := Fault.Fault_Alignment, level := (lvl : Int) } else
            { f with level := (lvl : Int) }
     ((fa.statuscode == Fault.Fault_None) = true → dcPermissionResult c acc d tp fa f2) ∧
     ((fa.statuscode == Fault.Fault_None) = false → f2 = fa)) ∧
    descriptorFlagsRel c acc f2 d (af, db) ∧
    FrameUpd c.ee (regsAt acc d t) u (evs ++ cas) (leafUpdate a d af db) ∧
    memAccesses cas = (match leafUpdate a d af db with
      | none => [] | some lu => [(false, lu.addr, 8), (true, lu.addr, 8)])



theorem dc_s1loop (perm : StDcPerms) (align : StDcAlignment) (H : L4Hyp s s0 va c wp0 w) {acc :
    AccessDescriptor} (I : DcScope s va acc c)
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false)
    (da : AccessDescriptor) (dip : AddressDescriptor) (desc : BitVec 128) (f : FaultRecord) (md nd :
        BitVec 128)
    (b1 b2 : Bool) (ws : TTWState) (hf : f.statuscode = Fault.Fault_None)
    (t : State) (ht : t.regs = s0.regs) (hm : t.mem = s.mem)
    {Pok : AccessDescriptor × AddressDescriptor × BitVec 128 × FaultRecord × BitVec 128 × BitVec 128
        × Bool × Bool ×
      TTWState → State → Prop} {Pth : FaultRecord × AddressDescriptor → State → Prop}
    (Kerr : ∀ (k : FaultKind) (l : Nat) (t' : State) (evs : List Event) (ad : AddressDescriptor),
      (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).2 = .error (k, l) → FrameEv t t' evs
          →
      ReadsLog (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).1 evs →
      Pth ({ f with statuscode := faultCode k, level := (l : Int) }, ad) t')
    (hTTE : ∀ {s' s0' : State}, L4Hyp s' s0' va c wp0 w → RegsFrameOk (CreateAccDescTTEUpdate acc)
        s0')
    (Kok : ∀ x u, DcLeafOut H acc f t x u → Pok x u) :
    RunsE (ArmFull.sailUntilFuelM 1048576 s1_loop0_condition (da, dip, desc, f, md, nd, b1, b2, ws)
      (s1_loop0_body c.regime va true acc w (w.txsz.toNat : Int) (w.txsz.toNat : Int))) t Pok Pth :=
          by
  have hepd : c.epd = false := by simp only [Bool.or_eq_false_iff] at hpre; exact hpre.1.1
  have hd128 : (w.d128 == 1#1) = false := by rw [H.zero.1]; decide
  refine RunsE.untilStep 1048575 ?_
  simp only [s1_loop0_body, Int.lt_irrefl, gt_iff_lt, decide_false, Bool.false_eq_true, ite_false,
      hd128]
  have W := s1walk_runs_cache c w c.regime acc va s0 t (envOf H) permRel
    (fun p tp d p' h hp => permRel_step p p' tp d h hp)
    (mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure ⟨_, by
      simp only [Bool.or_eq_false_iff] at hpre; exact hpre.1.2⟩)
    ht I.nonsecure hepd (startLevel_le c) f hf (walk_present_of_descMem I.descMem hpre t hm)
  refine RunsE.bind (RunsE.bind (RunsE.mono (RunsE.lift W) (fun r t1 hr => RunsE.pure ?_) (fun _ _
      h => h)))
  obtain ⟨evs, hfr, hlog, hwo⟩ := hr
  revert hwo
  cases hw : (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).2 with
  | error kl =>
    obtain ⟨k, l⟩ := kl
    intro hwo
    simp only [WalkOut] at hwo
    dsimp only
    have hne : (r.1.statuscode != Fault.Fault_None) = true := by
      rw [hwo]; cases k <;> rfl
    simp only [hne, ite_true]
    refine RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t2 g2 => RunsE.throw ?_))
    rw [hwo]
    exact Kerr k l t2 evs ad hw (by simpa using hfr.trans g2.ev) hlog
  | ok x =>
    obtain ⟨lvl, a, d, tp⟩ := x
    intro hwo
    simp only [WalkOut] at hwo
    obtain ⟨hr1, hra, hrd, hleaf, p, hpr, hop⟩ := hwo
    obtain ⟨da1, ad1, ws1, d1⟩ := r
    simp only at hr1 hra hrd hleaf hop
    subst hrd
    dsimp only
    have hn : (({ f with level := (lvl : Int) } : FaultRecord).statuscode != Fault.Fault_None) =
        false := by
      show (f.statuscode != Fault.Fault_None) = false
      rw [hf]; rfl
    rw [hr1]
    simp only [hn, Bool.false_eq_true, ite_false]
    have hg : (ws1.guardedpage == 1#1) = d1.getLsbD 50 := by
        rw [hleaf.gp]; cases d1.getLsbD 50 <;> rfl
    rw [hg]
    refine guard_step (d1.getLsbD 50) rfl ?_
    have hfr' : FrameEv (regsAt acc d1 t) (regsAt acc d1 t1) evs := hfr.regsAt acc d1
    have hs1 : (regsAt acc d1 t1).regs = (regsAt acc d1 s0).regs := regsAt_regs (by rw [hfr.1, ht])
    have hreg : (regsAt acc d1 t).regs = (regsAt acc d1 s0).regs := regsAt_regs ht
    have hmb : (regsAt acc d1 t).mem = t.mem := regsAt_mem acc d1 t
    have H' := H.regsAt acc d1
    have I' := I.regsAt d1
    have hTTE' := hTTE H'
    change RunsE _ (regsAt acc d1 t1) _ _
    generalize regsAt acc d1 s0 = S0 at hs1 hreg H' hTTE'
    generalize regsAt acc d1 t1 = t1 at hs1 hfr' ⊢
    clear hfr
    have hma := leaf_maRel H acc true d1 ws1.memattrs hleaf.memattrs
    refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.regsVal (align (w := w) I' d1 ws1.memattrs hma)
        hs1 ?_)))
    generalize hfa : (if dcAlignFault c acc d1 = true then
        ({ f with statuscode := Fault.Fault_Alignment, level := (lvl : Int) } : FaultRecord)
      else ({ f with level := (lvl : Int) } : FaultRecord)) = fa
    refine RunsE.bind (RunsE.mono (P := fun f2 t2 => Frame t1 t2 ∧
        ((fa.statuscode == Fault.Fault_None) = true → dcPermissionResult c acc d1 tp fa f2) ∧
        ((fa.statuscode == Fault.Fault_None) = false → f2 = fa))
      (RunsE.ite (fun hok => RunsE.lift (Runs.regsRuns
        (perm H' acc I' fa ws1 p d1 tp hpr hop hma) hs1 fun f2 t2 g2 hp2 =>
          ⟨g2, fun _ => hp2, fun h => by simp_all⟩))
        (fun hnok => RunsE.pure ⟨Frame.refl t1, fun h => absurd h hnok, fun _ => rfl⟩))
      (fun f2 t2 hq => ?_) (fun _ _ h => h))
    obtain ⟨g2, hperm, hnperm⟩ := hq
    have hs2 : t2.regs = S0.regs := by rw [g2.1, hs1]
    generalize hD : BitVec.updateSubrange (BitVec.updateSubrange desc 63 0 d1) 127 64 Zeros = D
    have hha : (w.ha == 1#1) = c.ha := by rw [H.fields.2.2.2]
    rw [hha]
    refine RunsE.bind (RunsE.mono (P := fun af t3 => Frame t2 t3 ∧ ∃ afv, afAllowed f2 afv ∧ af =
        (c.ha && afv))
      (RunsE.ite (fun hh => RunsE.lift (Runs.regsRuns (afAllowed_ok f2 S0) hs2 fun af t3 g3 h3 =>
          ⟨g3, af, h3, by simp [hh]⟩))
        (fun hh =>
            RunsE.pure ⟨Frame.refl t2, f2.statuscode == Fault.Fault_None, ?afF, by simp_all⟩))
      (fun af t3 hq3 => ?_) (fun _ _ h => h))
    case afF =>
      simp only [afAllowed]; split <;> simp_all <;> split <;> simp_all
    obtain ⟨g3, afv, haf, hafe⟩ := hq3
    have hs3 : t3.regs = S0.regs := by rw [g3.1, hs2]
    refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.regsRuns (dbAllowed_ok f2 S0) hs3 fun dbv t4 g4
        hdbA => ?_)))
    have hs4 : t4.regs = S0.regs := by rw [g4.1, hs3]
    have kind : ∀ b : Bool, (b && acc.write && !(acc.acctype == AccessType.AccessType_AT ||
        (acc.acctype == AccessType.AccessType_IC || acc.acctype == AccessType.AccessType_DC))) = (b
            && acc.write) := by
      intro b
      rcases I.kind.2 with h | h | h <;> rw [h.1,h.2] <;> cases b <;> rfl
    have hhd : (w.hd == 1#1) = c.hd := by
      have proj := H.proj
      simp only [wpProj, Prod.mk.injEq] at proj
      rw [proj.2.2.2.2.2.2.2.1, H.facts.hd]
    simp only [pure_bind, kind, hhd, H.zero.2.2.1, BitVec.reduceBEq, Bool.false_or]
    refine RunsE.pure ?_
    generalize hdbv : (dbv && c.ha && c.hd && BitVec.setWidth 1 (BitVec.join1 [BitVec.access D 51])
        == 1#1 &&
      acc.write) = db
    have happ : ∀ x y : Bool, (if y = true then
        Sail.BitVec.update (if x = true then Sail.BitVec.update D 10 (Bit 1#1)
        else D) 7 (Bit 0#1) else if x = true then Sail.BitVec.update D 10 (Bit 1#1) else D) =
        applyDescriptorFlags D x y := by
      intro x y; cases x <;> cases y <;> rfl
    simp only [happ]
    by_cases hch : applyDescriptorFlags D af db = D
    · simp only [hch, bne_self_eq_false, Bool.false_eq_true, ite_false, pure_bind]
      refine RunsE.pure (RunsE.pure ?_)
      unfold s1_loop0_condition
      refine RunsE.pure ?_
      simp only [beq_self_eq_true, Bool.true_or, ite_true]
      have hlow : D.setWidth 64 = d1 := by rw [← hD, slot_low]
      have hnone : leafUpdate a d1 af db = none := by
        have h := descriptorFlags_update a D af db
        simp only [hch, ite_true, hlow] at h
        exact h
      subst hfa
      refine Kok _ _ ⟨lvl, a, d1, tp, p, f2, af, db, evs, [], hw, hlog, hleaf, hpr, rfl,
        ⟨fun h => hperm h, fun h => hnperm h⟩, ⟨afv, dbv, haf, hdbA, hafe, ?_⟩, ?_, ?_⟩
      · rw [← hdbv, slot_bit51, hlow]
        unfold Cfg.dbmWritable
        ac_rfl
      · rw [hnone]
        exact (hfr'.trans (g2.trans (g3.trans g4)).ev).upd_none
      · rw [hnone]; rfl
    · have hne : (applyDescriptorFlags D af db != D) = true := by simp [hch]
      simp only [hne, ite_true]
      refine RunsE.bind (RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ 1619) fun l t5 g5 =>
        RunsE.liftFrame (FrameOk.undefAD l) fun _ t6 g6 => ?_)))
      have hs6 : t6.regs = S0.regs := by rw [g6.1, g5.1, hs4]
      refine RunsE.bind (RunsE.lift (Runs.regsFrameOk hTTE' hs6 fun tte t7 g7 => ?_))
      have hs7 : t7.regs = S0.regs := by rw [g7.1, hs6]
      refine RunsE.bind (RunsE.mono (P := fun b u => Frame t7 u ∧ b = false)
        (RunsE.ite (fun hr => RunsE.lift (Runs.regsRuns ((envOf H').el2 (by simpa using hr)) hs7
            fun b u gu hb => ⟨gu, hb⟩))
          (fun _ => RunsE.pure ⟨Frame.refl t7, rfl⟩))
        (fun b t8 hb8 => ?_) (fun _ _ h => h))
      obtain ⟨g8, rfl⟩ := hb8
      simp only [Bool.false_eq_true, ite_false, pure_bind]
      have hlow : D.setWidth 64 = d1 := by rw [← hD, slot_low]
      have hupd : leafUpdate a d1 af db = some ⟨a, d1, updVal d1 af db⟩ := by
        have h := descriptorFlags_update a D af db
        simp only [hch, ite_false, descriptorFlags_low, hlow] at h
        exact h
      have hlow' : D = d1.setWidth 128 := by rw [← hD, slot_def]
      have hX : applyDescriptorFlags D af db = (updVal d1 af db).setWidth 128 := by
          rw [hlow', apply_setWidth]
      have hF8 : FrameEv (regsAt acc d1 t) t8 evs := by
        have := hfr'.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8)))))).ev
        simpa using this
      have hs8 : t8.regs = S0.regs := hF8.1.trans hreg
      have hmo : memOf t8 = memOf t := by unfold memOf; rw [hF8.2.1, hmb]
      obtain ⟨hmem, hrd⟩ := walkFrom_leaf_read c (memOf t) va 4 c.startLevel c.tableBase0 {} lvl a
          d1 tp hw
      have hpres : DescPresent t8 ad1.paddress.address.toNat := by
        have := walk_present_of_descMem I.descMem hpre t hm a hmem
        unfold DescPresent at this ⊢; rw [hF8.2.1, hmb, hra]; exact this
      have hexp : readDesc (memOf t8) (w.ee == 1#1) ad1.paddress.address.toNat =
          Sail.BitVec.extractLsb D 63 0 := by
        rw [hmo, hra, ← H.fields.2.2.1, ← hrd, hlow', extract_low]
      rw [hX]
      refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.mono (memSwap_ok w.ee _ _ tte ad1 _ f2 t8
        (fun u hu => (envOf H').rme u (hu.trans hs8)) hpres hexp) fun r t9 hr9 => ?_)))
      obtain ⟨rfl, rd, wr, hrd9, hwr9, hreg9, hmem9, hev9, hc9, hcy9, ho9, htg9⟩ := hr9
      refine RunsE.pure (RunsE.pure (RunsE.pure (RunsE.pure ?_)))
      unfold s1_loop0_condition
      refine RunsE.pure ?_
      simp only [extract_low, slot_def, beq_self_eq_true, Bool.or_true, ite_true]
      subst hfa
      refine Kok _ _ ⟨lvl, a, d1, tp, p, f2, af, db, evs, [rd, wr], hw, hlog, hleaf, hpr, rfl,
        ⟨fun h => hperm h, fun h => hnperm h⟩, ⟨afv, dbv, haf, hdbA, hafe, ?_⟩, ?_, ?_⟩
      · rw [← hdbv, slot_bit51, hlow]
        unfold Cfg.dbmWritable
        ac_rfl
      · rw [hupd]
        refine hF8.then_upd ⟨hreg9, ?_, hev9, hc9, hcy9, ho9, htg9⟩
        rw [hmem9, hra, ← H.fields.2.2.1, hlow', extract_low, extract_low]
      · rw [hupd]
        obtain ⟨v1, k1, rfl⟩ := hrd9
        obtain ⟨v2, k2, x2, y2, rfl⟩ := hwr9
        simp [memAccesses, hra]


end IsaWitness.Std.Translate.Proof
