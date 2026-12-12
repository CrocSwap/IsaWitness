/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Tail
import all IsaWitness.Std.Forms.Sve.Whilelo.Model
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Base.Schema.Defs


public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open SimdAccess SimdLength

private theorem sizes (vl width : Nat)
    (valid : ValidImplementedVectorLength (vl : Int)) (hw : width ∈ [8,16,32,64]) :
    (Sail.Int.toNatChecked (Int.ediv vl 8) : Int) = Int.ediv (Sail.Int.toNatChecked (vl : Int)) 8 ∧
    Sail.Int.toNatChecked (Int.ediv vl width) * Sail.Int.toNatChecked (Int.ediv width 8) ≤
      Sail.Int.toNatChecked (Int.ediv vl 8) := by
  have h : vl ∈ [128,256,512,1024,2048] := by
    simp [ValidImplementedVectorLength] at valid ⊢
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h hw
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl <;> decide

private theorem read_run (r : Nat) (idx : BitVec 5) (s : State) (hr : r = 32 ∨ r = 64) :
    X_read idx.toNat r s = .ok (operand r idx s.regs) s := by
  rcases hr with rfl | rfl
  · rw [Regs.x_read32_total_spec _ _ idx.isLt]
    unfold operand
    split <;> rfl
  · rw [Regs.x_read64_total_spec _ _ idx.isLt]
    simp [operand]

theorem finish_run (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl)
    (hw : w ∈ [8,16,32,64]) (hr : r = 32 ∨ r = 64) :
    modelFinish pd vl w r rn rm s = (finish pd vl w r rn rm).run s := by
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := roundedLength_valid _ _
  obtain ⟨size, bound⟩ := sizes vl w (len ▸ valid) hw
  have widthOK : (w : Int) ∈ [8,16,32,64] := by simp at hw ⊢; omega
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  let n := Sail.Int.toNatChecked (Int.ediv vl w)
  have checked : Sail.Int.toNatChecked (p : Int) = p := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg p), Int.toNat_natCast]
  simp only [modelFinish, finish, Prog.run_peek, bind, EStateM.bind, Functor.map, EStateM.map,
    read_run _ _ _ hr, Sail.BitVec.castWidth_eq]
  exact tail_run pd p _ n w (operand r rn s.regs) (operand r rm s.regs) s cfg
    (by rw [len]; exact size) checked widthOK bound

end IsaWitness.Std.Forms.Sve.Whilelo
end
