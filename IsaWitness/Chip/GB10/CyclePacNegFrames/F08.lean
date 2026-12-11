/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import Std.Data.ExtHashMap.Basic
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all Std.Data.ExtDHashMap.Basic
import all ArmFull
import all Std.Data.ExtHashMap.Basic
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Single-command projection frame `c1253_paceff` for `CyclePacNegativeControl` (G7 compliant). -/

public section
namespace IsaWitness.Chip.GB10

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

private theorem draw_c1253_kept_F08 (site : Nat) (s : State) (h : site ≠ 1253) :
    (bumpState site s).choiceOcc.getD 1253 0 = s.choiceOcc.getD 1253 0 := by
  have e : (site == 1253) = false := beq_eq_false_iff_ne.mpr h
  simp [bumpState, Std.ExtHashMap.getD_insert, e]

set_option isawitness.sourceFrame.writeTactic "first | (apply draw_c1253_kept_F08; decide) | simp (config := {decide := true}) [bumpState, Std.ExtHashMap.getD_insert]" in
source_success_projection_frame c1253_paceff :
  (fun (regime : ArmFull.Regime) (wp : S1TTWParams) => AArch64_PACEffectiveTxSZ regime wp) using (fun (s : SequentialState Regs oracleChoiceSource) => s.choiceOcc.getD 1253 0)

end IsaWitness.Chip.GB10
end
