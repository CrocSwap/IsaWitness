/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.InventoryFour
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Forms.System.Hint.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open Sail ArmFull IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open scoped Classical

/-- The PACIASP classifier pair and the exact two witnesses in the pilot.
This is a particular classifier edge, not a totality claim about retry. -/
theorem pilotPaciasp :
    classifyForm (Forms.System.Hint.raw 3#4 1#3) = some Forms.System.Hint.form ∧
    Forms.System.Hint.form.seeIndex = 104 ∧
    classifyFormAbove 104 (Forms.System.Hint.raw 3#4 1#3) =
      some Forms.System.PaciaHint.form ∧
    104 < Forms.System.PaciaHint.form.seeIndex ∧
    lookup (put (put (put (put (put (fun _ => none : Snapshot FormWitness Unit)
      Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» (.excluded ()))
      Forms.Cssc.Abs.form (.enabled Forms.Cssc.Abs.witness))
      Forms.Branch.BTI.form (.enabled Forms.Branch.BTI.witness))
      Forms.System.Hint.form (.enabled Forms.System.Hint.witness))
      Forms.System.PaciaHint.form (.enabled Forms.System.PaciaHint.witness)) Forms.System.Hint.form = some Forms.System.Hint.witness ∧
    lookup (put (put (put (put (put (fun _ => none : Snapshot FormWitness Unit)
      Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» (.excluded ()))
      Forms.Cssc.Abs.form (.enabled Forms.Cssc.Abs.witness))
      Forms.Branch.BTI.form (.enabled Forms.Branch.BTI.witness))
      Forms.System.Hint.form (.enabled Forms.System.Hint.witness))
      Forms.System.PaciaHint.form (.enabled Forms.System.PaciaHint.witness)) Forms.System.PaciaHint.form = some Forms.System.PaciaHint.witness := by
  refine ⟨rfl, rfl, rfl, by decide +kernel, ?_, ?_⟩
  · rw [lookup_elsewhere (show Forms.System.PaciaHint.form ≠ Forms.System.Hint.form from
      fun h => by cases h)]
    exact lookup_iff.mpr (put_here _ _ _)
  · exact lookup_iff.mpr (put_here _ _ _)

/-- The explicit scope entry is exactly the V1 unsupported singleton. -/
theorem pilotFsqrt :
    Forms.unsupported = [Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary»] ∧
    (put (put (put (put (put (fun _ => none : Snapshot FormWitness Unit)
      Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» (.excluded ()))
      Forms.Cssc.Abs.form (.enabled Forms.Cssc.Abs.witness))
      Forms.Branch.BTI.form (.enabled Forms.Branch.BTI.witness))
      Forms.System.Hint.form (.enabled Forms.System.Hint.witness))
      Forms.System.PaciaHint.form (.enabled Forms.System.PaciaHint.witness)) Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» = some (.excluded ()) := by
  refine ⟨rfl, ?_⟩
  rw [put_elsewhere (show Forms.System.PaciaHint.form ≠
    Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» from fun h => by cases h)]
  rw [put_elsewhere (show Forms.System.Hint.form ≠
    Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» from fun h => by cases h)]
  rw [put_elsewhere (show Forms.Branch.BTI.form ≠
    Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» from fun h => by cases h)]
  rw [put_elsewhere (show Forms.Cssc.Abs.form ≠
    Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» from fun h => by cases h)]
  exact put_here _ _ _

end
end IsaWitness.Std.RegistryV2
