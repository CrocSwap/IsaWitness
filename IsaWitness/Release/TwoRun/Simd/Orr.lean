/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Decode

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Forms.Impl.Forms.VectorLogical.OrrReg
open IsaWitness.Release.FormsStep.VectorLogicalReg (step_OrrReg)

/-- ORR across either arrangement, allowing every destination and source overlap. -/
theorem orr_step {real : Type} [SailReal real] (x : Fields) (pc : Int) {s : State}
    (hr : UserReady form s) (he : Enabled form.seeIndex s) :
    (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s =
      .ok () (writeEnd (dst x) (value x (seen form.seeIndex s).regs)
        (BtiStep.bumpsState (sites x) (accessEnd (seen form.seeIndex s)))) := by
  let e := IsaWitness.Forms.Impl.VectorResult.sizedExecSpec sites dst value value_reads
  exact (decode_body (d := data) (E := e) rfl rfl step_OrrReg (real := real) x pc hr he.1).trans
    (vector_run (sites x) (dst x) (value x) (seen form.seeIndex s) he.2)

end IsaWitness.Release.TwoRun.Simd
