/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.ZeroLoopImage
public import IsaWitness.ModelIface.Arch.Interface.S3DcTranslate

/-! # D369/D1046: `AArch64_DataMemZero` produces `ZeroBlockImage` (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Step.S3Zva

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]

/-- The real descriptor update and the zero block are distinct memory effects. -/
def ZeroBlockImage (s t : State) (x : BitVec 64) (acc : AccessDescriptor) : Prop :=
  let n := zvaSizeS s.regs
  let va := Align_bits x n
  ∃ c ad u up, DcScope s va acc c ∧
    AArch64_TranslateAddress va acc true n (bumpState 1677 s) = .ok ad u ∧
    IsFault ad = false ∧
    u.regs = s.regs ∧ u.mem = applyUpdate c.ee s.mem up ∧ u.tags = s.tags ∧
    ZeroImage ad.paddress.address n u t

private theorem bind_okS_zdi {α β : Type} {x : SailM α} {k : α → SailM β} {s s' : State} {a : α}
    (hx : x s = .ok a s') : (x >>= k) s = k a s' := by
  change EStateM.bind x k s = k a s'
  unfold EStateM.bind; rw [hx]

private theorem advanceZero {α β : Type} {x : SailM α} {k : α → SailM β}
    {s t u : State} {a : α} {b : β}
    (h : (x >>= k) s = .ok b t) (hx : x s = .ok a u) : k a u = .ok b t :=
  (bind_okS_zdi hx).symm.trans h

private theorem bind_ok_elim_zdi {α β : Type} {x : SailM α} {k : α → SailM β}
    {s t : State} {b : β} (h : (x >>= k) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

/-- `AArch64_DataMemZero` on a returning path produces `ZeroBlockImage`. -/
theorem zeroData_image_of_scope {sX s t : State} {x : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    (tme : featureAt s.regs .FEAT_TME = false)
    (scope : DcScope s (Align_bits x (zvaSizeS s.regs)) acc c)
    (scopeZ : DcScope (bumpState 1677 s) (Align_bits x (zvaSizeS s.regs)) acc c)
    (hAbortNoOk : ∀ v f u1 u2, AArch64_Abort v f u1 ≠ .ok () u2)
    (hBytes : ∀ (ad : AddressDescriptor) (u : State),
      AArch64_TranslateAddress (Align_bits x (zvaSizeS s.regs)) acc true
        (zvaSizeS s.regs) (bumpState 1677 s) = .ok ad u →
      IsFault ad = false →
      ∀ i < zvaSizeS s.regs, ZvaByteOKS sX (ad.paddress.address + BitVec.ofNat 56 i))
    (h : AArch64_DataMemZero x (Align_bits x (zvaSizeS s.regs)) acc
      (zvaSizeS s.regs) s = .ok () t) :
    ZeroBlockImage s t x acc := by
  let z := bumpState 1677 s
  let n := zvaSizeS s.regs
  let va := Align_bits x n
  obtain ⟨ad, u, tr, _, up, _, hr, hm, htg, _, _⟩ := hDc.translateAddress_cache scopeZ n
  have ok : IsFault ad = false := by
    have hmte : HaveMTE2Ext () z = .ok false z := by
      rw [HaveMTE2Ext, feature_run, show z.regs = s.regs from rfl, mte]
    unfold AArch64_DataMemZero at h
    have h1 := advanceZero (u := z) h rfl
    have h2 := advanceZero (u := z) (a := false) h1 (by rw [bind_okS_zdi hmte]; rfl)
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h2
    have h3 := advanceZero (u := z) (a := false) h2 (by rw [bind_okS_zdi hmte]; rfl)
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h3
    have hc := advanceZero h3 tr
    split at hc
    · exfalso
      obtain ⟨_, _, o7, _⟩ := bind_ok_elim_zdi hc
      obtain ⟨_, _, _, hab⟩ := bind_ok_elim_zdi o7
      split at hab <;> exact hAbortNoOk _ _ _ _ hab
    · exact Bool.eq_false_iff.mpr (by assumption)
  have bytes := hBytes ad u tr ok
  obtain ⟨t', hrun', img⟩ :=
    zeroLoop_image (sX := sX) (regval := x) mte (hr ▸ tme) hr tr ok bytes
  rw [hrun'] at h
  cases h
  exact ⟨c, ad, u, up, scope, tr, ok, hr, hm, htg, img⟩

end IsaWitness.Std.Leak
