/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Request
import IsaWitness.Release.Export.TwoRunSimdAndPair
import IsaWitness.Release.Export.TwoRunSimdLoad

public section
namespace IsaWitness.Release.Export.TwoRunSimd
open Sail ArmFull IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Release.TwoRun.Simd
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate (target)
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate.Ldur
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

export _root_.IsaWitness.Release.TwoRun.Simd (ldur_request)

theorem w_ldur_request :
    ∃ (x : Fields) (_ : Nat) (S : SLab) (s t : State),
      UserReady form s ∧ UserReady form t ∧ Stable S form.seeIndex (target x.rt) ∧
      SLow S s t ∧ s.regs.FeatureImpl = t.regs.FeatureImpl ∧
      s.regs.bank_BitVec_64 = t.regs.bank_BitVec_64 ∧ s.regs.TSTATE = t.regs.TSTATE ∧
      s.regs.PSTATE.SM = t.regs.PSTATE.SM ∧
      (if x.rn.toNat = 31 then s.regs.SP_EL0 else Forms.AddSubShift.rd64 x.rn s.regs) =
      (if x.rn.toNat = 31 then t.regs.SP_EL0 else Forms.AddSubShift.rd64 x.rn t.regs) := by
  obtain ⟨S, s, t, es, et, _, _, h, _, _, hr, _, hs⟩ := vector_inputs 1 2
  refine ⟨⟨0, 1, 496, 31, 3⟩, 16, S, s, t, (hr _ ldur_ready).1, (hr _ ldur_ready).2,
    h _ _, hs, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [es, et] <;> rfl

end IsaWitness.Release.Export.TwoRunSimd
