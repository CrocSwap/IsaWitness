/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Whilelo.Fields
import IsaWitness.Std.Forms.Sve.Whilelo.Execute
import IsaWitness.Std.Forms.Sve.Length.GateRun
import IsaWitness.Std.Forms.Sve.Length.Run
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
open IsaWitness.Std.SveAccess
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

private theorem width_valid (x : Fields) : width x ∈ [8,16,32,64] := by
  have h : ∀ a : BitVec 2, Sail.Int.toNatChecked (Int.shiftl 8 a.toNat) ∈ [8,16,32,64] := by decide
  exact h x.size

private theorem rsize_valid (x : Fields) : rsize x = 32 ∨ rsize x = 64 := by
  have h : ∀ a : BitVec 1, Sail.Int.toNatChecked (Int.shiftl 32 a.toNat) = 32 ∨
      Sail.Int.toNatChecked (Int.shiftl 32 a.toNat) = 64 := by decide
  exact h x.sf

theorem decode_eq (x : Fields) (s : State) (bti : Bool)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (hb : featureAt s.regs .FEAT_BTI = bti) :
    decodeBody x s = (body bti x).run s := by
  unfold decodeBody decode_WHILELO_P_P_RR__ body
  apply withVL_run s cfg
  intro vl t valid len same
  have ht : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
  have bt : featureAt t.regs .FEAT_BTI = bti := by rw [same, hb]
  have step (on : enabled t.regs = true) :=
    EodCases.eod_bind bti (execute_WHILELO_P_P_RR__ vl (destination x).val (width x) x.rm.toNat x.rn.toNat .Cmp_LT (rsize x) true)
      (checkSVE (finish (destination x) vl (width x) (rsize x) x.rn x.rm))
      t bt ht.aarch64 ht.aa64el0 (execute_run _ _ _ _ _ _ t ht (by rw [same, len]) (width_valid x) (rsize_valid x) on)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl <;>
    apply gate_run bti t ht bt <;> exact step

end IsaWitness.Std.Forms.Sve.Whilelo
end
