/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5D.LaneTripleImage
public import IsaWitness.Cycle.Proof.L6.L5A.LaneAgree
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg

@[expose] public noncomputable section

/-! # L6 Lane L5D (`M3` A40): `LaneTripleStart` — varying low V0, V1 over `BitVec 128` (D1135)

Parameterizes any base GB10 LD3Lane state over arbitrary `(v0, v1) : BitVec 128 × BitVec 128`,
preserving all scalar user registers (PC, SP, X1=0xff0, flags, FPCR/FPSR, TLS), physical memory,
and `LaneAgree [0, 1]`, with injectivity into `UserRegs` for the D393 `ld3Count` lower bound.
-/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.L6.L5A

namespace IsaWitness.Cycle.Proof.L6.L5D
set_option autoImplicit false

/-- Write `v : BitVec 128` into the low 128 bits of vector register `i`, zero-extending to 2048. -/
def setVLow (i : Fin 32) (v : BitVec 128) (r : Regs) : Regs :=
  SimdReg.updateZ i (BitVec.zeroExtend 2048 v) r

/-- Parameterized LD3 start state with arbitrary low 128-bit values `(v0, v1)` in `V0` and `V1`. -/
def tripleStart (base : State) (v0 v1 : BitVec 128) : State :=
  { base with regs := setVLow 1 v1 (setVLow 0 v0 base.regs) }

private theorem extractLsb_zeroExtend_128 (v : BitVec 128) :
    (BitVec.zeroExtend 2048 v).extractLsb' 0 128 = v := by
  ext i hi
  have hi2 : i < 2048 := by omega
  simp [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, hi2]

theorem tripleStart_vlow0 (base : State) (v0 v1 : BitVec 128) :
    (projRegs (tripleStart base v0 v1)).vlow 0 = v0 := by
  simp [tripleStart, setVLow, projRegs, SimdReg.updateZ, extractLsb_zeroExtend_128]

theorem tripleStart_vlow1 (base : State) (v0 v1 : BitVec 128) :
    (projRegs (tripleStart base v0 v1)).vlow 1 = v1 := by
  simp [tripleStart, setVLow, projRegs, SimdReg.updateZ, extractLsb_zeroExtend_128]

theorem tripleStart_vlow_other (base : State) (v0 v1 : BitVec 128)
    {j : Fin 32} (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (projRegs (tripleStart base v0 v1)).vlow j = (projRegs base).vlow j := by
  have hn0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hn1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
  simp [tripleStart, setVLow, projRegs, SimdReg.updateZ, Ne.symm hn0, Ne.symm hn1]

theorem tripleStart_laneAgree (base : State) (v0 v1 : BitVec 128) :
    LaneAgree [0, 1] (projRegs base) (projRegs (tripleStart base v0 v1)) := by
  refine ⟨rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  exact (tripleStart_vlow_other base v0 v1 hj.1 hj.2).symm

theorem tripleStart_laneAgree_pair (base : State) (v0 v1 v0' v1' : BitVec 128) :
    LaneAgree [0, 1] (projRegs (tripleStart base v0 v1))
      (projRegs (tripleStart base v0' v1')) := by
  refine ⟨rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  rw [tripleStart_vlow_other base v0 v1 hj.1 hj.2,
      tripleStart_vlow_other base v0' v1' hj.1 hj.2]

theorem tripleStart_mem (base : State) (v0 v1 : BitVec 128) :
    (tripleStart base v0 v1).mem = base.mem := rfl

theorem tripleStart_memOf (base : State) (v0 v1 : BitVec 128) :
    memOf (tripleStart base v0 v1) = memOf base := rfl

theorem tripleStart_pc (base : State) (v0 v1 : BitVec 128) :
    (tripleStart base v0 v1).regs._PC = base.regs._PC := rfl

theorem tripleStart_el (base : State) (v0 v1 : BitVec 128) :
    (tripleStart base v0 v1).regs.PSTATE.EL = base.regs.PSTATE.EL := rfl

theorem tripleStart_gpr (base : State) (v0 v1 : BitVec 128) (i : Fin 31) :
    (projRegs (tripleStart base v0 v1)).gpr i = (projRegs base).gpr i := rfl

/-- Injectivity of `(v0, v1) ↦ projRegs (tripleStart base v0 v1)` over `BitVec 128 × BitVec 128`. -/
theorem tripleStart_projRegs_inj (base : State) :
    Function.Injective (fun p : BitVec 128 × BitVec 128 =>
      projRegs (tripleStart base p.1 p.2)) := by
  intro ⟨a0, a1⟩ ⟨b0, b1⟩ h
  have h0 : a0 = b0 := by
    have e := congrFun (congrArg UserRegs.vlow h) 0
    rwa [tripleStart_vlow0, tripleStart_vlow0] at e
  have h1 : a1 = b1 := by
    have e := congrFun (congrArg UserRegs.vlow h) 1
    rwa [tripleStart_vlow1, tripleStart_vlow1] at e
  rw [h0, h1]

/-- Varying only the low 64-bit lanes `(lo0, lo1) : BitVec 64 × BitVec 64` (with fixed high 64
bits `hi0, hi1`) yields an injective family of `2^128` distinct start projections (`ld3Count`). -/
def tripleStartLo64 (base : State) (hi0 hi1 lo0 lo1 : BitVec 64) : State :=
  tripleStart base (hi0 +++ lo0) (hi1 +++ lo1)

theorem tripleStartLo64_projRegs_inj (base : State) (hi0 hi1 : BitVec 64) :
    Function.Injective (fun p : BitVec 64 × BitVec 64 =>
      projRegs (tripleStartLo64 base hi0 hi1 p.1 p.2)) := by
  intro ⟨a0, a1⟩ ⟨b0, b1⟩ h
  dsimp only [tripleStartLo64] at h
  have h0 : hi0 +++ a0 = hi0 +++ b0 := by
    have e := congrFun (congrArg UserRegs.vlow h) 0
    rwa [tripleStart_vlow0, tripleStart_vlow0] at e
  have h1 : hi1 +++ a1 = hi1 +++ b1 := by
    have e := congrFun (congrArg UserRegs.vlow h) 1
    rwa [tripleStart_vlow1, tripleStart_vlow1] at e
  have ea : a0 = b0 := by
    ext i hi
    have e := congrArg (fun x : BitVec (64 + 64) => x.getLsbD i) h0
    simp only [BitVec.getLsbD_append, hi, ↓reduceIte] at e; exact e
  have eb : a1 = b1 := by
    ext i hi
    have e := congrArg (fun x : BitVec (64 + 64) => x.getLsbD i) h1
    simp only [BitVec.getLsbD_append, hi, ↓reduceIte] at e; exact e
  rw [ea, eb]

end IsaWitness.Cycle.Proof.L6.L5D
