/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemWriteReadyWH
import IsaWitness.ModelIface.Step.TwoRun.FetchPairHDE
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData

public import IsaWitness.ModelIface.Step.TwoRun.MemReadByteWH
public import IsaWitness.ModelIface.Step.TwoRun.MemReadGuardWH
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

/-- Readiness is unary. Each side may have different data and private memory.
The invariant ignores choice draws and is preserved by each read update. -/
structure ReadyN (pub : Nat → Prop) (P : State → Prop) (va : BitVec 64)
    (acc : AccessDescriptor) (n : Nat) : Prop where
  frame : ∀ {s t : State}, P s → Frame s t → P t
  lane : ∀ {s : State}, P s → ∀ i < n, ∀ flag, LaneReady pub P s
    (va + BitVec.ofNat 64 i) acc flag

abbrev Ready (pub : Nat → Prop) (P : State → Prop) (va : BitVec 64)
    (acc : AccessDescriptor) := ReadyN pub P va acc 16

variable {k : Nat}

theorem ReadyN.start (r : ReadyN pub P va acc (k+1)) (h : P s) : ∃ c, InScope s va acc c := by
  obtain ⟨c,i,_⟩ := r.lane h 0 (Nat.succ_pos _) false
  exact ⟨c,by simpa only [BitVec.add_zero] using i⟩

theorem framed {x y : State} (r : Related pub s t) (l : ReadyN pub P va acc (k+1))
    (m : ReadyN pub Q va acc (k+1)) (p : P s) (q : Q t) (a : Frame s x) (b : Frame t y)
    (occ : x.choiceOcc = y.choiceOcc) : Related pub x y := by
  obtain ⟨_,i⟩ := l.start p
  obtain ⟨_,j⟩ := m.start q
  exact ⟨r.left.keep i a.1, r.right.keep j b.1, by rw [a.1,b.1]; exact r.regs,
    a.2.2.2.1.trans (r.choice.trans b.2.2.2.1.symm),occ,by rw [a.2.1,b.2.1]; exact r.mem⟩

def readTail (k : Nat) (va : BitVec 64) (acc : AccessDescriptor) (flag : Bool)
    (init : BitVec ((k+1) * 8)) : SailM (BitVec ((k+1) * 8)) := do
  let mut bytes := init
  for i in [1:(k : Int):1]i do
    bytes ← do
      let b ← AArch64_MemSingle_read (BitVec.addInt va i) 1 acc flag
      pure (Sail.BitVec.updateSubrange bytes (Sail.Int.toNatChecked ((8 *i i) +i 7))
        (Sail.Int.toNatChecked (8 *i i)) (Sail.BitVec.castWidth b))
  pure bytes

theorem tail_pair (r : Related pub s t) (l : ReadyN pub P va acc (k+1)) (m : ReadyN pub Q va acc (k+1))
    (p : P s) (q : Q t) (A : DataLoadAcc acc)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (flag : Bool) (init init' : BitVec ((k+1) * 8)) :
    ∃ a x b y, readTail k va acc flag init s = .ok a x ∧ readTail k va acc flag init' t = .ok b y ∧
      (Related pub x y ∧ P x ∧ Q y) ∧ SameObs eraseValue s x t y := by
  unfold readTail
  simp only [bind_pure]
  refine range 1 k _ (fun _ u v => Related pub u v ∧ P u ∧ Q v) ?_ _ _ ⟨r,p,q⟩ ?_
  · intro i _ hi a b u v inv
    obtain ⟨h,pu,qv⟩ := inv
    obtain ⟨left,x,right,y,f,g,j,px,o,e⟩ := byte h (l.lane pu i (by omega) flag) (m.lane qv i (by omega) flag) A ord
    simp only [addInt_natCast]
    let put (v : BitVec ((k+1) * 8)) (z : BitVec 8) := Sail.BitVec.updateSubrange v
      (Sail.Int.toNatChecked (8 * (i : Int) + 7)) (Sail.Int.toNatChecked (8 * (i : Int)))
      (Sail.BitVec.castWidth z)
    refine ⟨put a left,x,put b right,y,?_,?_,⟨j,px,o⟩,e⟩
    · rw [bind_okS f]; rfl
    · rw [bind_okS g]; rfl
  · simp [RangeFold.boundsFrom, Int.add_comm]

def readBytes (k : Nat) (va : BitVec 64) (acc : AccessDescriptor) (init : BitVec ((k+1) * 8)) :
    SailM (BitVec ((k+1) * 8)) := do
  let b ← AArch64_MemSingle_read va 1 acc false
  let c ← ConstrainUnpredictable .Unpredictable_DEVPAGE2
  ArmFull.assert ((c == .Constraint_FAULT) || (c == .Constraint_NONE))
    "sail-inputs/03-v8_base.sail:28233.63-28233.64"
  readTail k va acc (if c == .Constraint_NONE then true else false)
    (Sail.BitVec.updateSubrange init 7 0 b)

theorem bytes_pair (r : Related pub s t) (l : ReadyN pub P va acc (k+1)) (m : ReadyN pub Q va acc (k+1))
    (p : P s) (q : Q t) (A : DataLoadAcc acc)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (init init' : BitVec ((k+1) * 8)) :
    ∃ a x b y, readBytes k va acc init s = .ok a x ∧ readBytes k va acc init' t = .ok b y ∧
      Related pub x y ∧ P x ∧ Q y ∧ SameObs eraseValue s x t y := by
  have ls := l.lane p 0 (Nat.succ_pos _) false
  have mt := m.lane q 0 (Nat.succ_pos _) false
  simp only [BitVec.add_zero] at ls mt
  obtain ⟨a,x,b,y,f,g,h,px,qy,e⟩ := byte r ls mt A ord
  obtain ⟨c,dx,dy,valid,occ⟩ := dev_pair h.counters h.choice
  have fx := frame_bump 1195 x
  have fy := frame_bump 1195 y
  obtain ⟨u,w,v,z,left,right,⟨rel,pw,qz⟩,obs⟩ := tail_pair (framed h l m px qy fx fy occ) l m
    (l.frame px fx) (m.frame qy fy) A ord (if c == .Constraint_NONE then true else false)
    (Sail.BitVec.updateSubrange init 7 0 a) (Sail.BitVec.updateSubrange init' 7 0 b)
  refine ⟨u,w,v,z,?_,?_,rel,pw,qz,e.trans ((SameObs.nil fx.2.2.1 fy.2.2.1).trans obs)⟩
  · unfold readBytes
    rw [bind_okS f,bind_okS dx,bind_okS (show ArmFull.assert _ _ (bumpState 1195 x) =
      .ok () (bumpState 1195 x) by rw [valid]; rfl)]
    exact left
  · unfold readBytes
    rw [bind_okS g,bind_okS dy,bind_okS (show ArmFull.assert _ _ (bumpState 1195 y) =
      .ok () (bumpState 1195 y) by rw [valid]; rfl)]
    exact right

end Crossing
end IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH
end
