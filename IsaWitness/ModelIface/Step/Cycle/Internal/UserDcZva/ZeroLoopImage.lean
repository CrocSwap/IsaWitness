/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroPhysicalImage
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Zva

/-! # D369/D1046: exact physical memory image of `AArch64_DataMemZero` loop (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Step.S3Zva
open IsaWitness.Std.Regime IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem bind_okS' {α β : Type} {x : SailM α} {k : α → SailM β} {s s' : State} {a : α}
    (hx : x s = .ok a s') : (x >>= k) s = k a s' := by
  change EStateM.bind x k s = k a s'
  unfold EStateM.bind; rw [hx]

private theorem zero_bind {α : Type} {x : SailM α} {k : α → SailM Unit} {s s' : State} {a : α}
    {Q : State → Prop} (hx : x s = .ok a s') (hk : ∃ t, k a s' = .ok () t ∧ Q t) :
    ∃ t, (x >>= k) s = .ok () t ∧ Q t := by
  rw [bind_okS' hx]; exact hk

private theorem finishLoop {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (k : β → SailM Unit)
    (P : Int → β → State → Prop) (s : State) (Q : State → Prop)
    (h0 : P range.start init s)
    (step : ∀ i b u, i ∈ range → P i b u →
      ∃ b' t, body i b u = .ok (.yield b') t ∧ P (i + range.step) b' t)
    (exit : ∀ i b u, i ∉ range → P i b u → k b u = .ok () u ∧ Q u) :
    ∃ t, (forIn range init body >>= k) s = .ok () t ∧ Q t := by
  suffices H : ∀ (b : β) (i : Int) (al : _) (u : State), P i b u →
      ∃ b' t, IntRange.forIn'.loop range (fun j _ b => body j b) b i al u = .ok b' t ∧
        k b' t = .ok () t ∧ Q t by
    obtain ⟨b, t, he, hk, ht⟩ := H init range.start (by simp) s h0
    have hs : (forIn range init body : SailM β) s = .ok b t := he
    exact ⟨t, (bind_okS' hs).trans hk, ht⟩
  intro b i al
  induction b, i, al using IntRange.forIn'.loop.induct range with
  | case1 b i al mem ih =>
    intro u hp
    obtain ⟨b1, v, h1, hv⟩ := step i b u mem hp
    obtain ⟨b2, t, he, ht⟩ := ih b1 v hv
    refine ⟨b2, t, ?_, ht⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem, bind_okS' h1]
    exact he
  | case2 b i al out =>
    intro u hp
    refine ⟨b, u, ?_, exit i b u out hp⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
/-- The block write starts at the actual translated PA, with the memory
left by the walk. Each successful step appends exactly one zero byte. -/
theorem zeroLoop_image {s u sX : State} {n : Nat} {regval va : BitVec 64}
    {acc : AccessDescriptor} {ad : AddressDescriptor}
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    (tme : featureAt u.regs .FEAT_TME = false)
    (regs : u.regs = s.regs)
    (tr : AArch64_TranslateAddress va acc true n (bumpState 1677 s) = .ok ad u)
    (ok : IsFault ad = false)
    (bytes : ∀ i < n, ZvaByteOKS sX (ad.paddress.address + BitVec.ofNat 56 i)) :
    ∃ t, AArch64_DataMemZero regval va acc n s = .ok () t ∧
      ZeroImage ad.paddress.address n u t := by
  have hm : ∀ v : State, v.regs = s.regs → HaveMTE2Ext () v = .ok false v := by
    intro v hv; rw [HaveMTE2Ext, feature_run, hv, mte]
  have ht : HaveTME () u = .ok false u := by rw [HaveTME, feature_run, tme]
  let z := bumpState 1677 s
  unfold AArch64_DataMemZero
  refine zero_bind (s' := z) rfl ?_
  refine zero_bind (s' := z) (a := false) (by rw [bind_okS' (hm z rfl)]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine zero_bind (s' := z) (a := false) (by rw [bind_okS' (hm z rfl)]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine zero_bind tr ?_
  simp only [ok, Bool.false_eq_true, ↓reduceIte]
  refine zero_bind ht ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [bind_assoc]
  refine finishLoop _ _ _ _ (fun i b v => 0 ≤ i ∧ i ≤ n ∧
    b.1.paddress.address = ad.paddress.address + BitVec.ofNat 56 i.toNat ∧
    ZeroImage ad.paddress.address i.toNat u v) u _
    ⟨by simp, by simp, by simp, ZeroImage.start _ _⟩ ?_ ?_
  · intro i b v hi hp
    obtain ⟨md, ms⟩ := b
    obtain ⟨lo, _, addr, img⟩ := hp
    simp only at addr
    have lt : i.toNat < n := by simp [Membership.mem] at hi; omega
    obtain ⟨st, t, hw, hf, nextImg⟩ :=
      img.write (sX := sX) md acc (by rw [addr]; exact bytes _ lt) addr
    refine ⟨({ md with paddress :=
      { md.paddress with address := BitVec.addInt md.paddress.address 1 } }, st),
      t, ?_, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · dsimp only
      refine (bind_okS' (a := false) (s' := v) ?_).trans ?_
      · rw [bind_okS' (hm v (img.2.2.1.trans regs))]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (bind_okS' hw).trans ?_
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rfl
    · show BitVec.addInt md.paddress.address 1 =
        ad.paddress.address + BitVec.ofNat 56 (i + 1).toNat
      rw [addr, show (i + 1).toNat = i.toNat + 1 by omega, BitVec.ofNat_add]
      show ad.paddress.address + BitVec.ofNat 56 i.toNat + BitVec.ofInt 56 1 = _
      rw [BitVec.add_assoc]; rfl
    · change ZeroImage _ (i + 1).toNat _ _
      rw [show (i + 1).toNat = i.toNat + 1 by omega]
      exact nextImg
  · intro i b v out hp
    obtain ⟨lo, hi, _, img⟩ := hp
    have eq : i.toNat = n := by simp [Membership.mem] at out; omega
    rw [eq] at img
    exact ⟨rfl, img⟩

end IsaWitness.Std.Leak
