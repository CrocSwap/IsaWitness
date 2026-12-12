/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Dup.Fields
import IsaWitness.Std.Forms.Sve.Dup.Finish
import all IsaWitness.Std.Forms.Sve.Dup.Model
import IsaWitness.Std.Forms.Sve.Access
import IsaWitness.Std.Forms.Sve.Length.GateRun
import IsaWitness.Std.Forms.Sve.Length.Run
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.Forms.Sve.Dup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
open IsaWitness.Std.SveAccess
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

theorem execute_run (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl)
    (on : enabled s.regs = true) :
    execute_DUP_Z_R__ vl zd.val w rn.toNat s = (checkSVE (finish zd vl w rn)).run s :=
  afterAccess s cfg on (modelFinish zd vl w rn) (finish zd vl w rn)
    (fun t ht => finish_run zd vl w rn t (ht.symm ▸ cfg) (by rw [ht, len]))

theorem decode_eq (x : Fields) (s : State) (bti : Bool)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (hb : featureAt s.regs .FEAT_BTI = bti) :
    decodeBody x s = (body bti x).run s := by
  unfold decodeBody decode_DUP_Z_R__ body
  apply withVL_run s cfg
  intro vl t valid len same
  have ht : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
  have bt : featureAt t.regs .FEAT_BTI = bti := by rw [same, hb]
  have step (on : enabled t.regs = true) :=
    EodCases.eod_bind bti (execute_DUP_Z_R__ vl (destination x).val (width x) x.rn.toNat)
      (checkSVE (finish (destination x) vl (width x) x.rn))
      t bt ht.aarch64 ht.aa64el0 (execute_run _ _ _ _ t ht (by rw [same, len]) on)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl <;>
    apply gate_run bti t ht bt <;> exact step

end IsaWitness.Std.Forms.Sve.Dup
end
