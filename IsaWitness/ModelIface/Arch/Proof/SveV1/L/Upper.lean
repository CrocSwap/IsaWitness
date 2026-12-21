/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Exception.Defs.MzVL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Exception.Internal.MzKeep
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveRuns
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000

def zBankL (s : State) := s.regs._Z

def zEffectL (a b : Vector (BitVec 2048) 32) : Prop :=
  ∀ j : Fin 32, b[j] = a[j] ∨ b[j] = ((a[j]).extractLsb' 0 128).zeroExtend 2048

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

private theorem updateL (a z : Vector (BitVec 2048) 32) (k : Nat) (h : zEffectL a z) :
    zEffectL a (vectorUpdate z k (Sail.BitVec.castWidth (m := 2048) (Sail.BitVec.zeroExtend
      (Sail.BitVec.extractLsb z[k]! (Int.toNatChecked (128 - 1)) 0) Functions.MAX_VL))) := by
  change zEffectL a (vectorUpdate z k ((z[k]!).extractLsb' 0 128 |>.zeroExtend 2048))
  intro j
  by_cases hk : k < 32
  · have eq := IsaWitness.Std.SimdReg.vectorUpdate_eq z ⟨k, hk⟩
      ((z[k]!).extractLsb' 0 128 |>.zeroExtend 2048)
    simp only at eq
    rw [eq]
    by_cases hj : j.val = k
    · subst k
      right
      simp only [Fin.getElem_fin, Vector.getElem_set_self,
        show z[j.val]! = z[j.val] by simp]
      rcases h j with e | e <;> simp only [Fin.getElem_fin] at e <;> rw [e]
      · apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
        cases (i <b 2048) <;> cases (i <b 128) <;> rfl
    · simpa [Vector.getElem_set, Ne.symm hj] using h j
  · simpa [vectorUpdate, Vector.set!, Array.setIfInBounds, hk] using h j


source_projection_frame cub_bankL : fun (u : Unpredictable) =>
    ConstrainUnpredictableBool u using zBankL

theorem mzLoopL (s t : State) (h : mzZloop 128 s = .ok () t) :
    zEffectL (zBankL s) (zBankL t) := by
  simp only [mzZloop] at h
  obtain ⟨x, u, hl, hp⟩ := bind_ok h
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at hp
  rw [← hp.2]
  refine forIn_inv (fun st => zEffectL (zBankL s) (zBankL st)) _ _ _ ?_ s x u
    (fun _ => .inl rfl) hl
  intro i v s' r t' hs' hf
  obtain ⟨w, ua, hc, hf⟩ := bind_ok hf
  have hca : zBankL ua = zBankL s' := by
    have := cub_bankL .Unpredictable_SVEZEROUPPER s'
    rw [hc] at this
    exact this
  rw [← hca] at hs'
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, EStateM.Result.ok.injEq] at hf
    rw [← hf.2]
    exact hs'
  · simp [bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, readReg, writeReg,
      pure, EStateM.pure] at hf
    obtain ⟨-, rfl⟩ := hf
    exact updateL _ _ (Int.toNatChecked i) hs'

source_projection_frame guardRegsL : fun (el : BitVec 2) => mzG el using (fun s : State => s.regs)
source_projection_frame lowerRegsL : fun (el : BitVec 2) => mzL el using (fun s : State => s.regs)
source_projection_frame restBankL : fun (vl : Int) => mzRest vl using zBankL
source_projection_frame enableRegsL : fun (el : BitVec 2) => IsSVEEnabled el
  using (fun s : State => s.regs)

open IsaWitness.Std.Regime

theorem vlEntryL (s t : State) (v : Int)
    (el : s.regs.PSTATE.EL = EL0) (no32 : noAArch32Above s.regs)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (ready : ImplementationParametersWellFormed s.regs)
    (len : SimdLength.lengthAt s.regs = 128) (run : mzVL s = .ok v t) :
    v = 128 ∧ t.regs = s.regs := by
  unfold mzVL at run
  obtain ⟨p, u, hp, run⟩ := bind_ok run
  change EStateM.Result.ok s.regs.PSTATE s = EStateM.Result.ok p u at hp
  cases hp
  obtain ⟨b, x, hb, run⟩ := bind_ok run
  have rx : x.regs = s.regs := by
    have := enableRegsL s.regs.PSTATE.EL s
    rw [hb] at this
    exact this
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, EStateM.Result.ok.injEq] at run
    exact ⟨run.1.symm, run.2 ▸ rx⟩
  · have l := SimdLength.currentLength_run x (rx ▸ el) (rx ▸ no32) (rx ▸ aa64) (rx ▸ ready)
    simp only [↓reduceIte, l, EStateM.Result.ok.injEq] at run
    rw [← run.1, ← run.2]
    exact ⟨by rw [rx, len], (BtiStep.bumpsState_regs _ x).trans rx⟩

theorem upperEntryL (el : BitVec 2) (s t : State)
    (h0 : s.regs.PSTATE.EL = EL0) (no32 : noAArch32Above s.regs)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (ready : ImplementationParametersWellFormed s.regs)
    (len : SimdLength.lengthAt s.regs = 128) (h : MaybeZeroSVEUppers el s = .ok () t) :
    zEffectL (zBankL s) (zBankL t) := by
  rw [mz_eqr] at h
  simp only [mzr] at h
  obtain ⟨b, u1, hd, h⟩ := bind_ok h
  have r1 : u1.regs = s.regs := by
    obtain ⟨b0, hb⟩ := undef_pure Undef.bool trivial (nextLabel 682 s) (bumpState 682 s)
    simp only [Undef.run] at hb
    simp [bind, EStateM.bind, occLabel_run, hb] at hd
    rw [← hd.2]; rfl
  obtain ⟨g, u2, hg, h⟩ := bind_ok h
  have r2 : u2.regs = u1.regs := by have := guardRegsL el u1; rw [hg] at this; exact this
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨le, u3, hle, h⟩ := bind_ok h
    have r3 : u3.regs = u2.regs := by have := lowerRegsL el u2; rw [hle] at this; exact this
    have r := r3.trans (r2.trans r1)
    cases le
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      simp only [← h.2, zBankL, r]
      exact fun _ => .inl rfl
    · simp only [↓reduceIte] at h
      obtain ⟨VL, u4, hvl, h⟩ := bind_ok h
      obtain ⟨rfl, r4⟩ := vlEntryL u3 u4 VL (r ▸ h0) (r ▸ no32) (r ▸ aa64)
        (r ▸ ready) (r ▸ len) hvl
      obtain ⟨_, u5, hzl, h⟩ := bind_ok h
      have z6 : zBankL t = zBankL u5 := by have := restBankL 128 u5; rw [h] at this; exact this
      rw [z6, show zBankL s = zBankL u4 by simp only [zBankL, r4, r]]
      exact mzLoopL u4 u5 hzl
  · simp only [↓reduceIte, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    simp only [← h.2, zBankL, r2, r1]
    exact fun _ => .inl rfl

end IsaWitness.Std.Exception
