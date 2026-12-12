/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.St1bBi.Finish
public import IsaWitness.Std.Forms.Sve.Access
import all IsaWitness.Std.Forms.Sve.St1bBi.Model
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Store

public section
namespace IsaWitness.Std.Forms.Sve.St1bBi
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

open SimdAccess SimdLength MemStep SveAccess
set_option maxRecDepth 12000

private theorem splitBind {α β : Type} (c : Prop) [Decidable c] (x y : SailM α) (k : α → SailM β) :
    ((if c then x else y) >>= k) = if c then x >>= k else y >>= k := by split <;> rfl

private theorem compare_model (x : Fields) (vl : Nat) :
    execute_ST1B_Z_P_BI__ vl (width x) (pg x).val 8 x.rn.toNat x.imm4.toInt (zt x).val =
      (CheckSVEEnabled () >>= fun _ => modelFinish x vl) := by
  unfold execute_ST1B_Z_P_BI__ modelFinish modelAfter modelAccess modelBase fetch modelReadBase modelStore modelStoreStep address lanes
  simp only [bind_assoc, pure_bind, splitBind]
  rfl

theorem execute_run (x : Fields) (vl : Nat) (s : State) (h : MemReady s)
    (len : lengthAt s.regs = vl)
    (on : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true) :
    execute_ST1B_Z_P_BI__ vl (width x) (pg x).val 8 x.rn.toNat x.imm4.toInt (zt x).val s =
      (checkSVE (finish x vl)).run s := by
  rw [compare_model]
  exact afterAccess s (config h) on (modelFinish x vl) (finish x vl)
    (fun t ht => finish_run x vl t (ready h ht) (by rw [ht, len]))

end IsaWitness.Std.Forms.Sve.St1bBi
end
