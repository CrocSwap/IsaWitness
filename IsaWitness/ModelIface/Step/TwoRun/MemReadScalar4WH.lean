/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemWriteReadyWH
import IsaWitness.ModelIface.Step.TwoRun.FetchPairHDE
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData

public import IsaWitness.ModelIface.Step.TwoRun.MemReadUnalignedWH
public import IsaWitness.ModelIface.Step.TwoRun.MemReadAlignedWH
import IsaWitness.Base.Tools.TwoRun

/-! Scalar four-byte loads at arbitrary byte offsets. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.ModelIface.Step.TwoRun.MemReadPairWH
namespace IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

open IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH
open IsaWitness.Std.TwoRun (SameObs)

namespace Crossing

variable {pub : Nat → Prop} {P Q : State → Prop} {s t : State}
  {va : BitVec 64} {acc : AccessDescriptor}

/-- A scalar load in one quantity translates once with the actual alignment
flag. Across a boundary it translates each byte, including after leaf updates. -/
def Backed4 (s : State) (va : BitVec 64) (acc : AccessDescriptor) (flag : Bool) : Prop :=
  ∃ c, InScope s va acc c ∧
    ∀ alt ∈ (translate c (memOf s) (accessOf acc flag) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < 4, isMMIO (pa + i) = false) ∧ pa + 4 ≤ 2 ^ 56 ∧
        ∀ i < 4, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome

def Ready4 (pub : Nat → Prop) (s : State) (va : BitVec 64) (acc : AccessDescriptor) : Prop :=
  (inQuantity16 va 4 → Backed4 s va acc (isAligned va 4)) ∧
  (¬ inQuantity16 va 4 → ∃ P, P s ∧ ReadyN pub P va acc 4)

private def guarded (s : State) : State :=
  skipState (guardSites s.regs) (bumpState 1641 (bumpState 1640 s))

private theorem guard_frame (s : State) : Frame s (guarded s) :=
  ((frame_bump 1640 s).trans (frame_bump 1641 _)).trans (frame_skip (guardSites s.regs) _)

private theorem reduce4 {c : Cfg} (r : Controls s) (i : InScope s va acc c)
    (A : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = false) (mis : isAligned va 4 = false) :
    ∃ seed, ∀ x : State, x.regs = s.regs →
      (inQuantity16 va 4 → ∃ a, AArch64_MemSingle_read__1 va 4 acc false false (guarded s) = .ok a x) →
      (¬ inQuantity16 va 4 → ∃ a, readBytes 3 va acc seed (preState s) = .ok a x) →
      ∃ v, Mem_read va 4 acc s = .ok v (LdstKit.bigEndState x) := by
  let u := bumpState 1640 s
  let q := bumpState 1641 u
  let z := guarded s
  let w := bumpState 1642 z
  have fq : Frame s q := (frame_bump _ _).trans (frame_bump _ _)
  have guard : AArch64_UnalignedAccessFaults acc va ((4 : Nat) : Int) q = .ok false z :=
    guard_run (inScope_same_regs_mem i fq.1 fq.2.1) (r.keep i fq.1) A ord _
  have al : IsAligned__1 va ((4 : Nat) : Int) = false :=
    isAligned1_false va 4 (by decide) mis
  have hlse : (HaveLSE2Ext () >>= fun fl =>
      if fl then AllInAlignedQuantity va ((4 : Nat) : Int) 16 else pure false) z =
      .ok (Align_bits (BitVec.subInt (BitVec.addInt va ((4 : Nat) : Int)) 1) 16 ==
        Align_bits va 16) z := by
    rw [bind_okS (show HaveLSE2Ext () z = .ok true z by
      rw [HaveLSE2Ext, feature_run, show z.regs = s.regs from (guard_frame s).1, r.mem.lse2])]
    simp only [↓reduceIte]
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert _ _ z = .ok () z by rfl)]
    rfl
  have high : (do let _ ← HaveLRCPC3Ext (); pure false : SailM Bool) (preState s) =
      .ok false (preState s) := by
    rw [bind_okS (show HaveLRCPC3Ext () (preState s) =
      .ok (featureAt (preState s).regs .FEAT_LRCPC3) (preState s) by rw [HaveLRCPC3Ext, feature_run])]
    rfl
  have seedRun : ∃ seed, (do
    let a ← occLabel 1641
    Sail.BitVec.castWidth (m := 4 * 8) <$> undefined_bitvector_at a (Sail.Int.toNatChecked (((4 : Nat) : Int) * 8))) u =
      .ok seed q := ⟨_,rfl⟩
  obtain ⟨seed,hs⟩ := seedRun
  refine ⟨seed,?_⟩
  intro x rx one many
  have be := LdstKit.bigEndian_run x (rx ▸ i.execEL0) (rx ▸ i.aarch64) (rx ▸ i.noA32) (rx ▸ i.aa64el0)
  have inner : ∃ v, Mem_read__2 va 4 acc false false s = .ok v (LdstKit.bigEndState x) := by
    unfold Mem_read__2
    dsimp only
    rw [bind_okS (show (do let a ← occLabel 1640; undefined_Constraint a ()) s =
      .ok _ u from rfl),bind_okS hs]
    simp only [al, gpr, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
      show (AccessType.AccessType_GPR == .AccessType_ASIMD) = false from rfl, Bool.false_and]
    rw [bind_okS guard]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [bind_assoc,bind_okS hlse]
    by_cases qty : inQuantity16 va 4
    · obtain ⟨a,run⟩ := one qty
      unfold inQuantity16 at qty
      rw [qty]
      simp only [↓reduceIte]
      rw [bind_okS (show (Sail.BitVec.castWidth (m := 4 * 8) <$>
        AArch64_MemSingle_read__1 va 4 acc false false) z = .ok (Sail.BitVec.castWidth a) x by
          simp only [Functor.map, EStateM.map, z, run]), bind_okS be]
      exact ⟨_,rfl⟩
    obtain ⟨a,bytes⟩ := many qty
    unfold inQuantity16 at qty
    simp only [qty, ↓reduceIte, Bool.false_eq_true]
    rw [bind_assoc,bind_okS (show ArmFull.assert _ _ z = .ok () z from rfl)]
    rw [bind_assoc,bind_okS (show ArmFull.assert _ _ z = .ok () z from rfl)]
    rw [bind_assoc,bind_okS (show (do
      let a ← occLabel 1642
      Sail.BitVec.castWidth (m := 2 * 8) <$> undefined_bitvector_at a 16) z = .ok _ w from rfl)]
    rw [bind_assoc,bind_okS (show (do
      let a ← occLabel 1643
      Sail.BitVec.castWidth (m := 2 * 8) <$> undefined_bitvector_at a 16) w = .ok _ (preState s) from rfl)]
    rw [bind_assoc,bind_okS high]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change ∃ v, (readBytes 3 va acc seed >>= fun value => do
      let big ← BigEndian .AccessType_GPR
      pure (Sail.BitVec.castWidth (m := 4 * 8) (if big then reverse_endianness value else value)))
      (preState s) = .ok v (LdstKit.bigEndState x)
    rw [bind_okS bytes,bind_okS be]
    exact ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := inner
  unfold Mem_read
  rw [bind_okS (show ArmFull.assert _ _ s = .ok () s from rfl)]
  simp only [Functor.map, EStateM.map,hv]
  exact ⟨_,rfl⟩

private theorem Ready4.scope (b : Ready4 pub s va acc) : ∃ c, InScope s va acc c := by
  by_cases qty : inQuantity16 va 4
  · obtain ⟨c,i,_⟩ := b.1 qty
    exact ⟨c,i⟩
  obtain ⟨_,p,l⟩ := b.2 qty
  exact l.start p

private theorem oneQuantity (r : Related pub s t)
    (tables : ∀ q c ac, cfgAt s q = some c →
      ∀ a ∈ (translate c (memOf s) ac q).reads, ∀ i < 8, pub (a + i))
    (bs : Backed4 s va acc false) (bt : Backed4 t va acc false)
    (A : DataLoadAcc acc) (ord : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (qty : inQuantity16 va 4) :
    ∃ a x b y, AArch64_MemSingle_read__1 va 4 acc false false (guarded s) = .ok a x ∧
      AArch64_MemSingle_read__1 va 4 acc false false (guarded t) = .ok b y ∧
      x.regs = s.regs ∧ y.regs = t.regs ∧ Related pub x y ∧ SameObs eraseValue s x t y := by
  obtain ⟨c,I,h⟩ := bs
  obtain ⟨d,J,k⟩ := bt
  have cfg := cfgAt_eq_of_walkRegsEqHDE (s₁ := s) (s₂ := t) r.regs va
  rw [I.cfg,J.cfg, Option.some.injEq] at cfg
  subst d
  have tab := tables va c (accessOf acc false) I.cfg
  have same : translate c (memOf t) (accessOf acc false) va =
      translate c (memOf s) (accessOf acc false) va := by
    apply readSetLocal
    intro e he i hi
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [r.mem _ (tab _ he i hi)]
  rw [same] at k
  have f := guard_frame s
  have g := guard_frame t
  have ls : memOf (guarded s) = memOf s := by unfold memOf; rw [f.2.1]
  have back : ∀ alt ∈ (translate c (memOf (guarded s)) (accessOf acc false) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < 4, isMMIO (pa + i) = false) ∧ pa + 4 ≤ 2 ^ 56 ∧
        (∀ i < 4, ((applyUpdate c.ee (guarded s).mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < 4, ((applyUpdate c.ee (guarded t).mem alt.update).get? (pa + i)).isSome) := by
    rw [ls,f.2.1,g.2.1]
    intro alt ha
    obtain ⟨pa,a,j,p,ok,ram,bound,l⟩ := h alt ha
    obtain ⟨_,_,_,_,ok',_,_,m⟩ := k alt ha
    rw [ok] at ok'
    cases ok'
    exact ⟨_,_,_,_,ok,ram,bound,l,m⟩
  have occ : (guarded s).choiceOcc = (guarded t).choiceOcc := by
    apply guard_occ (s := bumpState 1641 (bumpState 1640 s))
      (t := bumpState 1641 (bumpState 1640 t)) r.regs
    simp only [bumpState,r.counters]
  have l := r.left.keep I f.1
  have m := r.right.keep J g.1
  obtain ⟨a,x,b,y,e,h',alt,hx,hy,ex,ey,ef,rx,ry,cx,cy,oc,_,mx,my⟩ :=
    memSingleRead_chunk_pairWH false false (fun _ => ⟨rfl,ord⟩)
      l.regime l.mde l.hde l.tlb l.rme m.mde m.hde m.tlb m.rme
      (by rw [f.1,g.1]; exact r.regs) (f.2.2.2.1.trans (r.choice.trans g.2.2.2.1.symm))
      occ (by rw [f.2.1,g.2.1]; exact r.mem) (by rw [ls]; exact tab)
      (inScope_same_regs_mem I f.1 f.2.1) (inScope_same_regs_mem J g.1 g.2.1)
      A l.mem m.mem (by decide) (by simp) qty back
  have rx' := rx.trans f.1
  have ry' := ry.trans g.1
  refine ⟨a,x,b,y,hx,hy,rx',ry',
    ⟨r.left.keep I rx',r.right.keep J ry',by rw [rx',ry']; exact r.regs,
      (cx.trans f.2.2.2.1).trans (r.choice.trans (cy.trans g.2.2.2.1).symm),oc,?_⟩,
    (SameObs.nil f.2.2.1 g.2.2.1).trans ⟨e,h',ex,ey,ef⟩⟩
  intro pa hp
  rw [mx,my,f.2.1,g.2.1]
  exact applyUpdate_get?_agree_step c.ee r.mem alt.update pa hp

/-- Erased observations and public state for two ordinary four-byte reads.
The address need not be aligned and the two words need not be equal. -/
theorem scalar4 (r : Related pub s t)
    (tables : ∀ q c ac, cfgAt s q = some c →
      ∀ a ∈ (translate c (memOf s) ac q).reads, ∀ i < 8, pub (a + i))
    (bs : Ready4 pub s va acc) (bt : Ready4 pub t va acc)
    (A : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = false) :
    ∃ a x b y, (Mem.Call.read va 4 acc).run s = .ok a x ∧
      (Mem.Call.read va 4 acc).run t = .ok b y ∧ x.regs = s.regs ∧ y.regs = t.regs ∧
      x.choiceState = y.choiceState ∧ x.choiceOcc = y.choiceOcc ∧
      (∀ pa, pub pa → x.mem.get? pa = y.mem.get? pa) ∧ SameObs eraseValue s x t y := by
  by_cases al : isAligned va 4 = true
  · have qty := inQuantity16_of_aligned (n := 4) (by decide) al
    have l := bs.1 qty
    have m := bt.1 qty
    rw [al] at l m
    exact scalar r tables l m A gpr (by decide) al
  have mis := Bool.eq_false_iff.mpr al
  obtain ⟨_,i⟩ := bs.scope
  obtain ⟨_,j⟩ := bt.scope
  obtain ⟨seed,left⟩ := reduce4 r.left i A gpr ord mis
  obtain ⟨seed',right⟩ := reduce4 r.right j A gpr ord mis
  suffices ∃ x y : State, x.regs = s.regs ∧ y.regs = t.regs ∧ Related pub x y ∧
      SameObs eraseValue s x t y ∧
      (∃ a, Mem_read va 4 acc s = .ok a (LdstKit.bigEndState x)) ∧
      (∃ b, Mem_read va 4 acc t = .ok b (LdstKit.bigEndState y)) by
    obtain ⟨x,y,rx,ry,h,obs,⟨a,xa⟩,b,yb⟩ := this
    have f := frame_bigEndState x
    have g := frame_bigEndState y
    refine ⟨a,_,b,_,xa,yb,f.1.trans rx,g.1.trans ry,
      f.2.2.2.1.trans (h.choice.trans g.2.2.2.1.symm),
      bigEndState_choiceOcc_eq h.regs h.counters,?_,obs.trans (SameObs.nil f.2.2.1 g.2.2.1)⟩
    rw [f.2.1,g.2.1]; exact h.mem
  by_cases qty : inQuantity16 va 4
  · have l := bs.1 qty
    have m := bt.1 qty
    rw [mis] at l m
    obtain ⟨a,x,b,y,hx,hy,rx,ry,h,obs⟩ := oneQuantity r tables l m A ord qty
    exact ⟨x,y,rx,ry,h,obs,left x rx (fun _ => ⟨a,hx⟩) (fun n => (n qty).elim),
      right y ry (fun _ => ⟨b,hy⟩) (fun n => (n qty).elim)⟩
  obtain ⟨P,p,l⟩ := bs.2 qty
  obtain ⟨Q,q,m⟩ := bt.2 qty
  have f := prefix_frame s
  have g := prefix_frame t
  have rel := framed r l m p q f g (prefix_occ r.regs r.counters)
  obtain ⟨a,x,b,y,hx,hy,h,⟨_,rx⟩,⟨_,ry⟩,obs⟩ :=
    bytes_pair rel (l.keepRegs s.regs) (m.keepRegs t.regs)
      ⟨l.frame p f,f.1⟩ ⟨m.frame q g,g.1⟩ A ord seed seed'
  exact ⟨x,y,rx,ry,h,(SameObs.nil f.2.2.1 g.2.2.1).trans obs,
    left x rx (fun q => (qty q).elim) (fun _ => ⟨a,hx⟩),
    right y ry (fun q => (qty q).elim) (fun _ => ⟨b,hy⟩)⟩

end Crossing
end IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH
end
