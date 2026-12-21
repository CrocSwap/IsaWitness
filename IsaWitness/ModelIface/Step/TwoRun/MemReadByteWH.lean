/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemWriteReadyWH
import IsaWitness.ModelIface.Step.TwoRun.FetchPairHDE
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData

public import IsaWitness.ModelIface.Step.TwoRun.MemReadAlignedWH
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

/-- Unary readiness for one lane, including stability under its descriptor update. -/
def LaneReady (pub : Nat → Prop) (P : State → Prop) (s : State)
    (va : BitVec 64) (acc : AccessDescriptor) (flag : Bool) : Prop :=
  ∃ c, InScope s va acc c ∧
    (∀ a ∈ (translate c (memOf s) (accessOf acc flag) va).reads, ∀ i < 8, pub (a + i)) ∧
    ∀ alt ∈ (translate c (memOf s) (accessOf acc flag) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < 1, isMMIO (pa + i) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
        (∀ i < 1, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) ∧
        ∀ x : State, x.regs = s.regs → x.mem = applyUpdate c.ee s.mem alt.update → P x

variable {pub : Nat → Prop} {P Q : State → Prop} {s t : State}

/-- Pair the actual reads without relating the data returned. -/
theorem byte {acc : AccessDescriptor} {va : BitVec 64} {flag : Bool}
    (r : Related pub s t) (bs : LaneReady pub P s va acc flag)
    (bt : LaneReady pub Q t va acc flag) (A : DataLoadAcc acc)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = false) :
    ∃ a x b y, AArch64_MemSingle_read va 1 acc flag s = .ok a x ∧
      AArch64_MemSingle_read va 1 acc flag t = .ok b y ∧
      Related pub x y ∧ P x ∧ Q y ∧ SameObs eraseValue s x t y := by
  obtain ⟨c,I,tab,h⟩ := bs
  obtain ⟨d,J,_,k⟩ := bt
  have cfg := cfgAt_eq_of_walkRegsEqHDE (s₁ := s) (s₂ := t) r.regs va
  rw [I.cfg,J.cfg, Option.some.injEq] at cfg
  subst d
  have same : translate c (memOf t) (accessOf acc flag) va =
      translate c (memOf s) (accessOf acc flag) va := by
    apply readSetLocal
    intro e he i hi
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [r.mem _ (tab _ he i hi)]
  rw [same] at k
  have back : ∀ alt ∈ (translate c (memOf s) (accessOf acc flag) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < 1, isMMIO (pa + i) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
        (∀ i < 1, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < 1, ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome) := by
    intro alt ha
    obtain ⟨pa,a,g,p,ok,ram,bound,ls,_⟩ := h alt ha
    obtain ⟨pb,b,j,q,ok',_,_,lt,_⟩ := k alt ha
    rw [ok] at ok'
    cases ok'
    exact ⟨_,_,_,_,ok,ram,bound,ls,lt⟩
  obtain ⟨a,x,b,y,e,f,alt,hx,hy,ex,ey,ef,rx,ry,cx,cy,occ,ha,mx,my⟩ :=
    memSingleRead_chunk_pairWH false flag (fun _ => ⟨rfl,rfl,ord⟩)
      r.left.regime r.left.mde r.left.hde r.left.tlb r.left.rme
      r.right.mde r.right.hde r.right.tlb r.right.rme r.regs r.choice r.counters r.mem
      tab I J A r.left.mem r.right.mem (Or.inl rfl) (by simp)
      (inQuantity16_of_aligned (Or.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)) back
  obtain ⟨_,_,_,_,_,_,_,_,px⟩ := h alt ha
  obtain ⟨_,_,_,_,_,_,_,_,qy⟩ := k alt ha
  refine ⟨Sail.BitVec.castWidth a,x,Sail.BitVec.castWidth b,y,?_,?_,
    ⟨r.left.keep I rx,r.right.keep J ry,?_,cx.trans (r.choice.trans cy.symm),occ,?_⟩,
    px x rx mx,qy y ry my,e,f,ex,ey,ef⟩
  · simp only [AArch64_MemSingle_read, Functor.map, EStateM.map, hx]
  · simp only [AArch64_MemSingle_read, Functor.map, EStateM.map, hy]
  · rw [rx,ry]; exact r.regs
  · intro pa hp
    rw [mx,my]
    exact applyUpdate_get?_agree_step c.ee r.mem alt.update pa hp

/-- Pair two Sail ranges with private accumulators and a common public iteration count. -/
theorem range {β : Type} (first size : Nat) (body : Int → β → SailM (ForInStep β))
    (Inv : Nat → State → State → Prop)
    (step : ∀ (i : Nat), first ≤ i → i < first + size → ∀ a b u v, Inv i u v →
      ∃ a' x b' y, body i a u = .ok (.yield a') x ∧ body i b v = .ok (.yield b') y ∧
        Inv (i + 1) x y ∧ SameObs eraseValue u x v y)
    (left right : β) (h0 : Inv first s t) {r : IntRange}
    (hr : r = RangeFold.boundsFrom first size) :
    ∃ a x b y, (forIn (m := SailM) r left body) s = .ok a x ∧
      (forIn (m := SailM) r right body) t = .ok b y ∧
      Inv (first + size) x y ∧ SameObs eraseValue s x t y := by
  subst hr
  have aux (remaining start : Nat) (hs : first ≤ start) (h : start + remaining = first + size)
      (a b : β) (u v : State)
      (modular : (↑start - (RangeFold.boundsFrom first size).start) %
       (RangeFold.boundsFrom first size).step = 0)
      (hI : Inv start u v) :
      ∃ m x n y,
        IntRange.forIn'.loop (RangeFold.boundsFrom first size) (fun i _ b => body i b)
          a start modular u = .ok m x ∧
        IntRange.forIn'.loop (RangeFold.boundsFrom first size) (fun i _ b => body i b)
          b start modular v = .ok n y ∧ Inv (first + size) x y ∧ SameObs eraseValue u x v y := by
    induction remaining generalizing start a b u v with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.boundsFrom first size := by
        rw [RangeFold.mem_boundsFrom]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside,
        IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      have atEnd : start = first + size := by omega
      subst atEnd
      exact ⟨_, _, _, _, rfl, rfl, hI, SameObs.nil rfl rfl⟩
    | succ k ih =>
      have mem : (start : Int) ∈ RangeFold.boundsFrom first size :=
        RangeFold.mem_boundsFrom.mpr ⟨by omega, by omega⟩
      obtain ⟨a',x,b',y,l,r,inv,obs⟩ := step start hs (by omega) a b u v hI
      obtain ⟨m,w,n,z,p,q,post,e⟩ :=
        ih (start + 1) (by omega) (by omega) a' b' x y (by simp [RangeFold.boundsFrom]) inv
      refine ⟨m,w,n,z,?_,?_,post,obs.trans e⟩
      · rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem, bind_okS l]
        exact p
      · rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem, bind_okS r]
        exact q
  exact aux size first (Nat.le_refl _) rfl left right s t (by simp [RangeFold.boundsFrom]) h0

end Crossing
end IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH
end
