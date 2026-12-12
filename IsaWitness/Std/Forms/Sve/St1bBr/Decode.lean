/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Fields
import IsaWitness.Std.Forms.Sve.St1bBr.Execute
import IsaWitness.Std.Forms.Sve.Length.GateRun
import IsaWitness.Std.Forms.Sve.Length.Run
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.Forms.Sve.St1bBr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
open IsaWitness.Std.SveAccess Bytes MemStep
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

theorem decode_eq (x : Fields) (s : State) (bti : Bool)
    (h : MemReady s) (hb : featureAt s.regs .FEAT_BTI = bti) :
    decodeBody x s = (body bti x).run s := by
  unfold decodeBody decode_ST1B_Z_P_BR__ body
  apply withVL_run s (config h)
  intro vl t valid len same
  have ht : ReadyBtiStep.ExecutionConfig t.regs := config (ready h same)
  have bt : featureAt t.regs .FEAT_BTI = bti := by rw [same, hb]
  have step (on : enabled t.regs = true) :=
    EodCases.eod_bind bti (execute_ST1B_Z_P_BR__ vl (width x) (pg x).val x.rm.toNat 8 x.rn.toNat (zt x).val)
      (checkSVE (finish x vl))
      t bt ht.aarch64 ht.aa64el0 (execute_run x vl t (ready h same) (by rw [same, len]) on)
  cases x.rm == 31#5 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
    rcases valid with rfl | rfl | rfl | rfl | rfl <;>
      apply gate_run bti t ht bt <;> exact step
  · apply gate_run bti t ht bt
    intro _
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedBody t bt ht.aarch64 ht.aa64el0 rfl

end IsaWitness.Std.Forms.Sve.St1bBr
end
