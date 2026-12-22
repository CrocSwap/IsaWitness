/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH
import IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH

/-! Coupling the two four- or eight-byte lanes of a store across a quantity boundary. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
namespace IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
variable [IsaWitness.ModelIface.Step.StepFacts]

structure Controls (s : State) : Prop where
  regime : runVal (TranslationRegime EL0) s = some .Regime_EL20
  mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1
  hde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1
  tlb : Register.__tlb_enabled.get s.regs = false
  rme : featureAt s.regs .FEAT_RME = false
  mem : MemPremises s

structure Related (pub : Nat → Prop) (s t : State) : Prop where
  left : Controls s
  right : Controls t
  regs : WalkRegsEqHDE s.regs t.regs
  choice : s.choiceState = t.choiceState
  counters : s.choiceOcc = t.choiceOcc
  mem : ∀ p, pub p → s.mem.get? p = t.mem.get? p

structure Lane (n : Nat) (pub : Nat → Prop) (acc : AccessDescriptor) (c : Cfg) (s t : State)
    (va : BitVec 64) (pa : Nat) (u : Option LeafUpdate) : Prop where
  left : InScope s va acc c
  right : InScope t va acc c
  hit : okResult (translate c (memOf s) (accessOf acc true) va) = some (pa,u)
  tab : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads, ∀ i < 8, pub (a + i)
  ram : ∀ i < n, isMMIO (pa + i) = false
  bound : pa + n ≤ 2 ^ 56
  qty : inQuantity16 va n
  size : n = 4 ∨ n = 8

variable {n : Nat} {pub : Nat → Prop} {s t x y : State} {acc : AccessDescriptor} {c : Cfg}
  {va next : BitVec 64} {pa pb : Nat} {u w : Option LeafUpdate}

theorem Controls.keep (h : Controls s) (i : InScope s va acc c) (reg : x.regs = s.regs) :
    Controls x := by
  obtain ⟨_, f⟩ := cfgAt_facts i.cfg
  obtain ⟨_, g⟩ := cfgAt_facts (cfgAt_some_of_regs i.cfg reg)
  exact ⟨g.regime.trans (f.regime.symm.trans h.regime), reg ▸ h.mde, reg ▸ h.hde,
    reg ▸ h.tlb, reg ▸ h.rme, reg ▸ h.mem.lse2, reg ▸ h.mem.noMTE2,
    (runVal_regs (alignmentEnforced_det s i.execEL0) reg).trans h.mem.noAlignCheck⟩

theorem Lane.same (a : Lane n pub acc c s t va pa u) (r : Related pub s t) :
    translate c (memOf t) (accessOf acc true) va = translate c (memOf s) (accessOf acc true) va := by
  apply readSetLocal
  intro d hd i hi
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  rw [r.mem _ (a.tab _ hd i hi)]

theorem Lane.ok (a : Lane n pub acc c s t va pa u) :
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ p attr g gp, alt.outcome = .ok p attr g gp ∧
        (∀ i < n, isMMIO (p + i) = false) ∧ p + n ≤ 2 ^ 56 := by
  obtain ⟨atrs, ng, gp, hs⟩ := UserView.okResult_singleton _ pa u a.hit
  intro alt halt
  rw [hs, List.mem_singleton] at halt
  subst alt
  exact ⟨_, _, _, _, rfl, a.ram, a.bound⟩

abbrev Transfer (s : State) (c : Cfg) (va : BitVec 64) (acc : AccessDescriptor)
    (v : BitVec (n * 8)) (t : State) :=
  StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n (Sail.BitVec.castWidth v) t

theorem Lane.run (a : Lane n pub acc c s t va pa u) (r : Related pub s t)
    (gpr : acc.acctype = .AccessType_GPR) (A : StoreAcc acc)
    (v v' : BitVec (n * 8)) :
    ∃ x y, AArch64_MemSingle_set__1 va n acc true false v s = .ok () x ∧
      AArch64_MemSingle_set__1 va n acc true false v' t = .ok () y ∧
      x.choiceOcc = y.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y ∧
      Transfer s c va acc v x ∧ Transfer t c va acc v' y := by
  obtain ⟨x, y, l, h, oc, obs⟩ := single_pairWH (n := n) r.left.regime r.left.mde r.left.hde
    r.left.tlb r.left.rme r.right.mde r.right.hde r.right.tlb r.right.rme r.regs
    r.choice r.counters r.mem a.tab a.left a.right gpr a.ok false v v' A
    r.left.mem r.right.mem (by have := a.size; omega) (by simp) a.qty
  obtain ⟨_, b, e, p⟩ := storeSingle_run (n := n) true v a.left A r.left.mem.lse2
    r.left.mem.noMTE2 (by have := a.size; omega) a.qty a.ok
  obtain ⟨_, d, f, q⟩ := storeSingle_run (n := n) true v' a.right A r.right.mem.lse2
    r.right.mem.noMTE2 (by have := a.size; omega) a.qty (by rw [a.same r]; exact a.ok)
  have ex : b = x := by injection e.symm.trans l
  have ey : d = y := by injection f.symm.trans h
  exact ⟨x, y, l, h, oc, obs, ex ▸ p, ey ▸ q⟩

theorem Lane.nextLane (a : Lane n pub acc c s t va pa u) (b : Lane n pub acc c s t next pb w)
    (r : Related pub s t) (priv : ∀ i < n, ¬ pub (pa + i)) (oc : x.choiceOcc = y.choiceOcc)
    {v v' : BitVec (n * 8)} (left : Transfer s c va acc v x) (right : Transfer t c va acc v' y) :
    ∃ w', Lane n pub acc c x y next pb w' ∧ Related pub x y := by
  obtain ⟨ix,⟨w',hit⟩,tab,rx,cx,memx,_⟩ := carry b.left a.hit b.hit b.tab priv left
  obtain ⟨iy,_,_,ry,cy,memy,_⟩ := carry (va := va) (pa := pa) (u := u) (w := w)
    (pb := pb) (pubMem := pub) b.right (by rw [a.same r]; exact a.hit)
    (by rw [b.same r]; exact b.hit) (by rw [b.same r]; exact b.tab) priv right
  exact ⟨w', ⟨ix,iy,hit,tab,b.ram,b.bound,b.qty,b.size⟩, r.left.keep a.left rx,
    r.right.keep a.right ry, by rw [rx,ry]; exact r.regs, cx.trans (r.choice.trans cy.symm),
    oc, fun p hp => (memx _ hp).trans
      ((MemReadPPairWH.applyUpdate_get?_agree_step c.ee r.mem u _ hp).trans (memy _ hp).symm)⟩

def halves (va : BitVec 64) (acc : AccessDescriptor) (lo hi : BitVec (n * 8)) : SailM Unit := do
  AArch64_MemSingle_set__1 va n acc true false lo
  AArch64_MemSingle_set__1 (Sail.BitVec.addInt va (n : Int)) n acc true false hi

theorem two_lanes (a : Lane n pub acc c s t va pa u)
    (b : Lane n pub acc c s t (Sail.BitVec.addInt va (n : Int)) pb w)
    (r : Related pub s t) (priv : ∀ i < n, ¬ pub (pa + i))
    (gpr : acc.acctype = .AccessType_GPR) (A : StoreAcc acc)
    (lo hi lo' hi' : BitVec (n * 8)) :
    ∃ x y, halves va acc lo hi s = .ok () x ∧ halves va acc lo' hi' t = .ok () y ∧
      x.choiceOcc = y.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y := by
  obtain ⟨_,_,l,h,oc,ev,p,q⟩ := a.run r gpr A lo lo'
  obtain ⟨_,d,f⟩ := a.nextLane b r priv oc p q
  obtain ⟨_,_,l',h',oc',ev',p',q'⟩ := d.run f gpr A hi hi'
  unfold halves
  refine ⟨_,_,(bind_okS l).trans l', (bind_okS h).trans h', oc', ?_⟩
  obtain ⟨es,fs,le,re,eq⟩ := ev
  obtain ⟨gs,hs,lg,rg,eq'⟩ := ev'
  exact ⟨es ++ gs, fs ++ hs, by rw [lg,le,List.append_assoc],
    by rw [rg,re,List.append_assoc], by rw [List.map_append,List.map_append,eq,eq']⟩

theorem Lane.starting (a : Lane n pub acc c s t va pa u) :
    Lane n pub acc c (crossStart s) (crossStart t) va pa u := by
  have fs : Frame s (crossStart s) := start_frame s
  have ft : Frame t (crossStart t) := start_frame t
  have mem : memOf (crossStart s) = memOf s := by unfold memOf; rw [fs.2.1]
  exact ⟨inScope_same_regs_mem a.left fs.1 fs.2.1, inScope_same_regs_mem a.right ft.1 ft.2.1,
    by rw [mem]; exact a.hit, by rw [mem]; exact a.tab, a.ram, a.bound, a.qty, a.size⟩

theorem cross_pairWH (a : Lane n pub acc c s t va pa u)
    (b : Lane n pub acc c s t (Sail.BitVec.addInt va (n : Int)) pb w)
    (r : Related pub s t) (priv : ∀ i < n, ¬ pub (pa + i))
    (gpr : acc.acctype = .AccessType_GPR) (A : StoreAcc acc)
    (aligned : isAligned va n = true)
    (le : runVal (BigEndian acc.acctype) s = some false)
    (le' : runVal (BigEndian acc.acctype) t = some false)
    (qty : ¬ inQuantity16 va (n * 2)) (v v' : BitVec (n * 2 * 8)) :
    ∃ x y, Mem_set__2 va (n * 2) acc true false v s = .ok () x ∧
      Mem_set__2 va (n * 2) acc true false v' t = .ok () y ∧ x.choiceOcc = y.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y := by
  have fs : Frame s (crossStart s) := start_frame s
  have ft : Frame t (crossStart t) := start_frame t
  have oc : (start s).choiceOcc = (start t).choiceOcc := by
    unfold start
    refine MemReadPPairWH.bigEndState_choiceOcc_eq ?_ ?_
    · exact r.regs
    simp only [bumpState, r.counters]
  have rel : Related pub (crossStart s) (crossStart t) :=
    ⟨r.left.keep a.left fs.1, r.right.keep a.right ft.1, by rw [fs.1,ft.1]; exact r.regs,
     fs.2.2.2.1.trans (r.choice.trans ft.2.2.2.1.symm), by simp only [crossStart,bumpState,oc],
     by rw [fs.2.1,ft.2.1]; exact r.mem⟩
  have both := two_lanes a.starting b.starting rel priv gpr A
  have run : Runs (Mem_set__2 va (n * 2) acc true false v) s (fun _ x =>
      Runs (Mem_set__2 va (n * 2) acc true false v') t (fun _ y =>
        x.choiceOcc = y.choiceOcc ∧
        IsaWitness.Std.TwoRun.SameObs eraseValue (crossStart s) x (crossStart t) y)) := by
    apply cross_run a.size v a.left gpr r.left.mem aligned le qty
    intro lo hi
    obtain ⟨x,_,l,_⟩ := both lo hi 0 0
    refine ⟨(),x,l,?_⟩
    apply cross_run a.size v' a.right gpr r.right.mem aligned le' qty
    intro lo' hi'
    obtain ⟨z,y,l',h',rest⟩ := both lo hi lo' hi'
    have eq : z = x := by injection l'.symm.trans l
    subst z
    exact ⟨(),y,h',rest⟩
  obtain ⟨_,x,l,_,y,h,counters,obs⟩ := run
  unfold IsaWitness.Std.TwoRun.SameObs at obs
  rw [fs.2.2.1,ft.2.2.1] at obs
  exact ⟨x,y,l,h,counters,obs⟩

end IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH
end
