/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.MzKeep
import IsaWitness.ModelIface.Arch.Exception.Defs.MzKeep
public import IsaWitness.ModelIface.Arch.Exception.Internal.MzSplit
public import IsaWitness.ModelIface.Arch.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Exception.Internal.LoopInv
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (footprint, SVE): `MaybeZeroSVEUppers` keeps the low 128 bits of every Z register
(`SubFootprints.sve_keeps_v`).
The Z loop truncates each Z[n] to the current vector length VL, and every successful
`CurrentVL_read` returns
VL in {128, …, 2048}. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

source_projection_frame mzG_zlow : fun (el : BitVec 2) => mzG el using zlow
source_projection_frame mzL_zlow : fun (el : BitVec 2) => mzL el using zlow
source_projection_frame mzVL_zlow : mzVL using zlow
source_projection_frame mzRest_zlow : fun (vl : Int) => mzRest vl using zlow
source_projection_frame cub_zlow : fun (u : Unpredictable) =>
    ConstrainUnpredictableBool u using zlow

theorem low_keep (x : BitVec 2048) (VL : Int) (h1 : 128 ≤ VL) (h2 : VL ≤ 2048) :
    (Sail.BitVec.castWidth (m := 2048) (Sail.BitVec.zeroExtend
      (Sail.BitVec.extractLsb x (Int.toNatChecked (VL - 1)) 0) Functions.MAX_VL)).extractLsb' 0 128
          =
      x.extractLsb' 0 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Sail.BitVec.extractLsb, Sail.BitVec.zeroExtend, Sail.BitVec.castWidth_eq, Functions.MAX_VL,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Int.toNatChecked, Sail.Int.toNatChecked]
  have h3 : (1 : Int) ≤ VL := by omega
  have h4 : i ≤ VL.toNat - 1 := by omega
  simp [h3, h4, hi, show i < 2048 by omega]


theorem forIn_inv {β : Type} (P : State → Prop) (range : IntRange) (init : β)
    (f : Int → β → SailM (ForInStep β)) (hb : ∀ i v s r t, P s → f i v s = .ok r t → P t)
    (s : State) (r : β) (t : State) (hs : P s) (h : forIn range init f s = .ok r t) : P t :=
  intRange_forIn_inv P range init (fun i _ v => f i v) (fun i _ => hb i) s r t hs h

theorem zupd_low (z : Vector (BitVec 2048) 32) (k : Nat) (VL : Int) (h1 : 128 ≤ VL) (h2 : VL ≤ 2048)
    (j : Fin 32) :
    ((vectorUpdate z k (Sail.BitVec.castWidth (m := 2048) (Sail.BitVec.zeroExtend
      (Sail.BitVec.extractLsb z[k]! (Int.toNatChecked (VL - 1)) 0)
          Functions.MAX_VL)))[j]).extractLsb' 0 128 =
      (z[j]).extractLsb' 0 128 := by
  by_cases hk : k < 32
  · have := IsaWitness.Std.SimdReg.vectorUpdate_eq z ⟨k, hk⟩ (Sail.BitVec.castWidth (m := 2048)
      (Sail.BitVec.zeroExtend
      (Sail.BitVec.extractLsb z[k]! (Int.toNatChecked (VL - 1)) 0) Functions.MAX_VL))
    simp only at this
    rw [this]
    by_cases hj : j.val = k
    · have hz : z[k]! = z[k] := by simp [hk]
      simp only [Fin.getElem_fin, hj, Vector.getElem_set_self, hz]
      exact low_keep _ VL h1 h2
    · simp [Vector.getElem_set, Ne.symm hj]
  · have : vectorUpdate z k (Sail.BitVec.castWidth (m := 2048) (Sail.BitVec.zeroExtend
        (Sail.BitVec.extractLsb z[k]! (Int.toNatChecked (VL - 1)) 0) Functions.MAX_VL)) = z := by
      simp [vectorUpdate, Vector.set!, Array.setIfInBounds, hk]
    rw [this]

theorem mzZloop_keep (VL : Int) (h1 : 128 ≤ VL) (h2 : VL ≤ 2048) (s t : State) (h : mzZloop VL s =
    .ok () t) :
    zlow t = zlow s := by
  simp only [mzZloop] at h
  obtain ⟨x, u, hl, hp⟩ := bind_ok h
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at hp
  rw [← hp.2]
  refine forIn_inv (fun st => zlow st = zlow s) _ _ _ ?_ s x u rfl hl
  intro i v s' r t' hs' hf
  obtain ⟨w, ua, hc, hf⟩ := bind_ok hf
  have hca : zlow ua = zlow s' := by
      have := cub_zlow .Unpredictable_SVEZEROUPPER s'; rw [hc] at this; exact this
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, EStateM.Result.ok.injEq] at hf
    rw [← hf.2, hca, hs']
  · simp [bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, readReg, writeReg,
      pure,
      EStateM.pure] at hf
    obtain ⟨-, rfl⟩ := hf
    funext j
    have e := zupd_low ua.regs._Z (Int.toNatChecked i) VL h1 h2 j
    simp only [zlow] at e hca hs' ⊢
    rw [e]
    exact (congrFun hca j).trans (congrFun hs' j)

theorem curVL_range (s : State) (v : Int) (t : State) (h : CurrentVL_read () s = .ok v t) : 128 ≤ v
    ∧ v ≤ 2048 := by
  unfold CurrentVL_read at h
  obtain ⟨_, u1, -, h⟩ := bind_ok h
  obtain ⟨vl, u2, -, h⟩ := bind_ok h
  unfold __ArmCertRequireVectorLength at h
  obtain ⟨_, u3, ha, h⟩ := bind_ok h
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rw [← h.1]
  by_cases hc : ((vl == 128) || ((vl == 256) || ((vl == 512) || ((vl == 1024) || (vl == 2048))))) =
      true
  · simp only [Bool.or_eq_true, beq_iff_eq] at hc
    omega
  · simp [ArmFull.assert, PreSail.assert, hc, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
      at ha

theorem mzVL_range (s : State) (v : Int) (t : State) (h : mzVL s = .ok v t) : 128 ≤ v ∧ v ≤ 2048 :=
    by
  unfold mzVL at h
  obtain ⟨_, u1, -, h⟩ := bind_ok h
  obtain ⟨b, u2, -, h⟩ := bind_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    rw [← h.1]; omega
  · simp only [↓reduceIte] at h
    exact curVL_range _ _ _ h

/-- `MaybeZeroSVEUppers` keeps the low 128 bits of every Z register (the AArch64 V registers). -/
theorem mz_keeps_v (el : BitVec 2) (s t : State) (h : MaybeZeroSVEUppers el s = .ok () t) (i : Fin
    32) :
    (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
  suffices hz : zlow t = zlow s from congrFun hz i
  rw [mz_eqr] at h
  simp only [mzr] at h
  obtain ⟨b, u1, hd, h⟩ := bind_ok h
  have z1 : zlow u1 = zlow s := by
    obtain ⟨b0, hb⟩ := undef_pure Undef.bool trivial (nextLabel 682 s) (bumpState 682 s)
    simp only [Undef.run] at hb
    simp [bind, EStateM.bind, occLabel_run, hb, pure, EStateM.pure] at hd
    rw [← hd.2]; rfl
  obtain ⟨g, u2, hg, h⟩ := bind_ok h
  have z2 : zlow u2 = zlow u1 := by have := mzG_zlow el u1; rw [hg] at this; exact this
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨le, u3, hle, h⟩ := bind_ok h
    have z3 : zlow u3 = zlow u2 := by have := mzL_zlow el u2; rw [hle] at this; exact this
    cases le
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      rw [← h.2, z3, z2, z1]
    · simp only [↓reduceIte] at h
      obtain ⟨VL, u4, hvl, h⟩ := bind_ok h
      have z4 : zlow u4 = zlow u3 := by have := mzVL_zlow u3; rw [hvl] at this; exact this
      have hr := mzVL_range _ _ _ hvl
      obtain ⟨_, u5, hzl, h⟩ := bind_ok h
      have z5 : zlow u5 = zlow u4 := mzZloop_keep VL hr.1 hr.2 u4 u5 hzl
      have z6 : zlow t = zlow u5 := by have := mzRest_zlow VL u5; rw [h] at this; exact this
      rw [z6, z5, z4, z3, z2, z1]
  · simp only [↓reduceIte, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    rw [← h.2, z2, z1]

end IsaWitness.Std.Exception
