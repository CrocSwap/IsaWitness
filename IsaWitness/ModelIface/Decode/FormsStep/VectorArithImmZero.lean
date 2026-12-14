/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowShrnA
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowShrnB
public import IsaWitness.ModelIface.Decode.FixedBits

@[expose] public noncomputable section
/-! # Decode.FormsStep.VectorArithImmZero: `immh = 0#4` `Error_See "asimdimm"` lemmas
for `SqrshrnVector`, `SqrshrunVector`, `UqrshrnVector` (D1100) -/
set_option autoImplicit false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithImmZero
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit

theorem step_sqrshrnVector_zero {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State)
    (ready : UserReady Form.sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd s)
    (pinned : word &&& Form.mask
        Form.sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =
      Form.value Form.sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = 0#4)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd) r)
        [.bInt .SEE] (.raise (fun _ => .Error_See "asimdimm"))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨7, by change 7 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4)
    (fld word 29 1) (fld word 30 1) _ = _
  have f11 : fld word 11 1 = 1#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have f29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hrd, hrn, f11, himmb, himmh, f29, hq]
  simp only [decode_sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
    BitVec.reduceBEq, ↓reduceIte, Prog.run, bind, EStateM.bind]; rfl

theorem step_sqrshrunVector_zero {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State)
    (ready : UserReady
      Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd s)
    (pinned : word &&& Form.mask
        Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd =
      Form.value Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = 0#4)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd) r)
        [.bInt .SEE] (.raise (fun _ => .Error_See "asimdimm"))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨15, by change 15 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4)
    (fld word 30 1) _ = _
  have f11 : fld word 11 1 = 1#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  rw [hrd, hrn, f11, himmb, himmh, hq]
  simp only [decode_sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd,
    BitVec.reduceBEq, ↓reduceIte, Prog.run, bind, EStateM.bind]; rfl

theorem step_uqrshrnVector_zero {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State)
    (ready : UserReady Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd s)
    (pinned : word &&& Form.mask
        Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =
      Form.value Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = 0#4)
    (himmb : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd) r)
        [.bInt .SEE] (.raise (fun _ => .Error_See "asimdimm"))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨11, by change 11 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4)
    (fld word 29 1) (fld word 30 1) _ = _
  have f11 : fld word 11 1 = 1#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have f29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hrd, hrn, f11, himmb, himmh, f29, hq]
  simp only [decode_uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
    BitVec.reduceBEq, ↓reduceIte, Prog.run, bind, EStateM.bind]; rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithImmZero
