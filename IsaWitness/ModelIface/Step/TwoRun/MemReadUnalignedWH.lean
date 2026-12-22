/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemWriteReadyWH
import IsaWitness.ModelIface.Step.TwoRun.FetchPairHDE
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData

public import IsaWitness.ModelIface.Step.TwoRun.MemReadSequenceWH
import IsaWitness.Base.Tools.TwoRun

/-! Two-run sequencing of byte reads across a quantity boundary. -/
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

def preState (s : State) : State :=
  bumpState 1643 (bumpState 1642
    (skipState (guardSites s.regs) (bumpState 1641 (bumpState 1640 s))))

theorem prefix_frame (s : State) : Frame s (preState s) :=
  ((((frame_bump 1640 s).trans (frame_bump 1641 _)).trans
    (frame_skip (guardSites s.regs) _)).trans (frame_bump 1642 _)).trans (frame_bump 1643 _)

theorem prefix_occ (hw : WalkRegsEqHDE s.regs t.regs) (occ : s.choiceOcc = t.choiceOcc) :
    (preState s).choiceOcc = (preState t).choiceOcc := by
  have bump (n : Nat) {x y : State} (h : x.choiceOcc = y.choiceOcc) :
      (bumpState n x).choiceOcc = (bumpState n y).choiceOcc := by
    unfold bumpState; simp only [h]
  exact bump 1643 (bump 1642 (guard_occ hw (bump 1641 (bump 1640 occ))))

theorem cross (mis : va.toNat % 8 ≠ 0) :
    (Align_bits (BitVec.subInt (BitVec.addInt va (16 : Int)) 1) 16 == Align_bits va 16) = false := by
  apply Bool.eq_false_iff.mpr; intro he
  have e := congrArg BitVec.toNat (eq_of_beq he)
  have a (x : BitVec 64) : (Align_bits x 16).toNat = x.toNat / 16 * 16 :=
    by
      unfold Align_bits Align_int Slice_int get_slice_int fdiv_int
      simp [Sail.BitVec.toNatInt, Sail.BitVec.length]
      have := x.isLt
      rw [ite_eq_right (fun h => by
        have : ¬ ((x.toNat : Int) < 0) := by omega
        simp_all)]
      omega
  rw [a,a] at e
  have v : BitVec.subInt (BitVec.addInt va 16) 1 = va + 15#64 := by
    simp [BitVec.subInt,BitVec.addInt,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [v,BitVec.toNat_add] at e
  simp only [BitVec.toNat_ofNat] at e
  omega

theorem reduce (r : Controls s) (l : Ready pub P va acc) (p : P s)
    (A : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = false) (mis : va.toNat % 8 ≠ 0) :
    ∃ seed, ∀ b x, readBytes 15 va acc seed (preState s) = .ok b x → P x →
      ∃ v, Mem_read__1 va 16 acc true s = .ok v (LdstKit.bigEndState x) := by
  let u := bumpState 1640 s
  let q := bumpState 1641 u
  let z := skipState (guardSites s.regs) q
  let w := bumpState 1642 z
  have fq : Frame s q := (frame_bump _ _).trans (frame_bump _ _)
  obtain ⟨_,si⟩ := l.start p
  obtain ⟨_,i⟩ := l.start (l.frame p fq)
  have guard : AArch64_UnalignedAccessFaults acc va ((16 : Nat) : Int) q = .ok false z :=
    guard_run i (r.keep si fq.1) A ord _
  have al : IsAligned__1 va (Int.toNatChecked (((16 : Nat) : Int).ediv 2)) = false :=
    isAligned1_false va 8 (by simp) (by simp [isAligned, mis])
  have hlse : (HaveLSE2Ext () >>= fun fl =>
      if fl then AllInAlignedQuantity va ((16 : Nat) : Int) 16 else pure false) z = .ok false z := by
    rw [bind_okS (show HaveLSE2Ext () z = .ok true z by
      rw [HaveLSE2Ext, feature_run, show z.regs = s.regs from (frame_skip _ q).1, r.mem.lse2])]
    simp only [↓reduceIte]
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert _ _ z = .ok () z by rfl),show (Align_bits (BitVec.subInt (BitVec.addInt va ((16 : Nat) : Int)) 1) 16 == Align_bits va 16) = false from cross mis]
    rfl
  have high : (do let _ ← HaveLRCPC3Ext (); pure false : SailM Bool) (preState s) =
      .ok false (preState s) := by
    rw [bind_okS (show HaveLRCPC3Ext () (preState s) =
      .ok (featureAt (preState s).regs .FEAT_LRCPC3) (preState s) by rw [HaveLRCPC3Ext, feature_run])]
    rfl
  have seedRun : ∃ seed, (do
    let a ← occLabel 1641
    Sail.BitVec.castWidth (m := 16 * 8) <$> undefined_bitvector_at a (Sail.Int.toNatChecked (((16 : Nat) : Int) * 8))) u =
      .ok seed q := ⟨_,rfl⟩
  obtain ⟨seed,hs⟩ := seedRun
  refine ⟨seed,?_⟩
  intro b x bytes px
  obtain ⟨_,j⟩ := l.start px
  have be := LdstKit.bigEndian_run x j.execEL0 j.aarch64 j.noA32 j.aa64el0
  have inner : ∃ v, Mem_read__2 va 16 acc true false s = .ok v (LdstKit.bigEndState x) := by
    unfold Mem_read__2
    dsimp only
    rw [bind_okS (show (do let a ← occLabel 1640; undefined_Constraint a ()) s =
      .ok _ u from rfl),bind_okS hs]
    simp only [al, gpr, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
      show (AccessType.AccessType_GPR == .AccessType_ASIMD) = false from rfl,
      Bool.false_and]
    rw [bind_okS guard]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [bind_assoc,bind_okS hlse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc,bind_okS (show ArmFull.assert _ _ z = .ok () z from rfl)]
    rw [bind_assoc,bind_okS (show ArmFull.assert _ _ z = .ok () z from rfl)]
    rw [bind_assoc,bind_okS (show (do
      let a ← occLabel 1642
      Sail.BitVec.castWidth (m := 8 * 8) <$> undefined_bitvector_at a 64) z = .ok _ w from rfl)]
    rw [bind_assoc,bind_okS (show (do
      let a ← occLabel 1643
      Sail.BitVec.castWidth (m := 8 * 8) <$> undefined_bitvector_at a 64) w = .ok _ (preState s) from rfl)]
    rw [bind_assoc,bind_okS high]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change ∃ v, (readBytes 15 va acc seed >>= fun value => do
      let big ← BigEndian .AccessType_GPR
      pure (Sail.BitVec.castWidth (m := 16 * 8) (if big then reverse_endianness value else value)))
      (preState s) = .ok v (LdstKit.bigEndState x)
    rw [bind_okS bytes,bind_okS be]
    exact ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := inner
  unfold Mem_read__1
  rw [bind_okS (show ArmFull.assert _ _ s = .ok () s from rfl)]
  simp only [Functor.map, EStateM.map,hv]
  exact ⟨_,rfl⟩

theorem ReadyN.keepRegs {n : Nat} (l : ReadyN pub P va acc n) (regs : Regs) :
    ReadyN pub (fun s => P s ∧ s.regs = regs) va acc n := by
  constructor
  · exact fun ⟨p,h⟩ f => ⟨l.frame p f,f.1.trans h⟩
  · intro s hp i hi flag
    obtain ⟨c,I,T,k⟩ := l.lane hp.1 i hi flag
    refine ⟨c,I,T,?_⟩
    intro alt ha
    obtain ⟨a,b,g,p,e,h,j,m,u⟩ := k alt ha
    exact ⟨a,b,g,p,e,h,j,m,fun x rx mx => ⟨u x rx mx, rx.trans hp.2⟩⟩

/-- A misaligned pair of 64-bit loads uses the byte path, with no data-equality premise.
Only the two unary readiness invariants and public initial state are needed. -/
theorem pair (r : Related pub s t) (l : Ready pub P va acc) (m : Ready pub Q va acc)
    (p : P s) (q : Q t) (A : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = false) (mis : va.toNat % 8 ≠ 0) :
    ∃ a x b y, Mem_read__1 va 16 acc true s = .ok a x ∧ Mem_read__1 va 16 acc true t = .ok b y ∧
      x.regs = s.regs ∧ y.regs = t.regs ∧ Related pub x y ∧ P x ∧ Q y ∧
      SameObs eraseValue s x t y := by
  obtain ⟨seed,left⟩ := reduce r.left l p A gpr ord mis
  obtain ⟨seed',right⟩ := reduce r.right m q A gpr ord mis
  have f := prefix_frame s
  have g := prefix_frame t
  have rel := framed r l m p q f g (prefix_occ r.regs r.counters)
  obtain ⟨a,x,b,y,hx,hy,h,⟨px,rx⟩,⟨qy,ry⟩,obs⟩ :=
    bytes_pair rel (l.keepRegs s.regs) (m.keepRegs t.regs)
      ⟨l.frame p f,f.1⟩ ⟨m.frame q g,g.1⟩ A ord seed seed'
  obtain ⟨v,xa⟩ := left a x hx px
  obtain ⟨w,yb⟩ := right b y hy qy
  have fx := frame_bigEndState x
  have fy := frame_bigEndState y
  exact ⟨v,_,w,_,xa,yb,fx.1.trans rx,fy.1.trans ry,
    framed h l m px qy fx fy (bigEndState_choiceOcc_eq h.regs h.counters),
    l.frame px fx,m.frame qy fy,
    (SameObs.nil f.2.2.1 g.2.2.1).trans (obs.trans (SameObs.nil fx.2.2.1 fy.2.2.1))⟩

end Crossing
end IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH
end
