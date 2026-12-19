/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Load
public import IsaWitness.Release.TwoRun.Simd.Sample

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Forms.Impl.Forms.SimdFpImmediate (target)
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate.Ldur
open IsaWitness.Forms.Impl.Forms.SimdFpUnsigned (transferSize)

theorem ldur_ok {real : Type} [SailReal real] (x : Fields) (pc : Int)
    (w : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize) {s t : State} {v : BitVec (w.bytes * 8)}
    (hw : transferSize x.high x.size = some w)
    (hr : UserReady form s) (he : LoadEnabled form.seeIndex x.rn s)
    (hread : loadRead w.bytes x.rn x.imm (seen form.seeIndex s)
      (readStart x.rn (seen form.seeIndex s)) = .ok v t) :
    ∃ u, (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .ok () u ∧
      (u.regs._Z[target x.rt]).extractLsb' 0 128 = v.zeroExtend 128 := by
  refine ⟨loadEnd (target x.rt) v t, ?_, ?_⟩
  · rw [ldur_step x pc w hw hr he, hread]
  · rw [load_lanes, ite_eq_left (Eq.refl _)]

end IsaWitness.Release.TwoRun.Simd
