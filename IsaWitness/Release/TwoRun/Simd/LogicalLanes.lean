/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Lanes
public import IsaWitness.Release.TwoRun.Simd.And
public import IsaWitness.Release.TwoRun.Simd.Orr

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Forms.Impl.Forms.VectorLogical.And in
theorem and_lanes {real : Type} [SailReal real] (x : Fields) (pc : Int) {s : State}
    (hr : UserReady form s) (he : Enabled form.seeIndex s) :
    ∃ t, (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .ok () t ∧
      ∀ j : Fin 32, (t.regs._Z[j]).extractLsb' 0 128 =
        if dst x = j then
          let n := if wide x then 128 else 64
          ((SimdReg.readV (srcN x) n s.regs) &&&
            (SimdReg.readV (srcM x) n s.regs)).zeroExtend 128
        else (s.regs._Z[j]).extractLsb' 0 128 := by
  refine ⟨_, and_step x pc hr he, fun j => ?_⟩
  rw [write_lanes, BtiStep.bumpsState_regs, accessEnd, BtiStep.bumpsState_regs]
  rfl

open IsaWitness.Forms.Impl.Forms.VectorLogical.OrrReg in
theorem orr_lanes {real : Type} [SailReal real] (x : Fields) (pc : Int) {s : State}
    (hr : UserReady form s) (he : Enabled form.seeIndex s) :
    ∃ t, (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .ok () t ∧
      ∀ j : Fin 32, (t.regs._Z[j]).extractLsb' 0 128 =
        if dst x = j then
          let n := if wide x then 128 else 64
          ((SimdReg.readV (srcN x) n s.regs) |||
            (SimdReg.readV (srcM x) n s.regs)).zeroExtend 128
        else (s.regs._Z[j]).extractLsb' 0 128 := by
  refine ⟨_, orr_step x pc hr he, fun j => ?_⟩
  rw [write_lanes, BtiStep.bumpsState_regs, accessEnd, BtiStep.bumpsState_regs]
  rfl

end IsaWitness.Release.TwoRun.Simd
