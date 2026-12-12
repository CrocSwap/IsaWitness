/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ptrue.Finish
public import IsaWitness.Std.Forms.Sve.Access
import all IsaWitness.Std.Forms.Sve.Ptrue.Model
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Std.Forms.Sve.Ptrue
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
open IsaWitness.Std.SveAccess
set_option maxRecDepth 12000

theorem execute_run (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl)
    (hw : width ∈ [8,16,32,64])
    (on : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true) :
    execute_PTRUE_P_S__ vl pd.val width pat false s = (checkSVE (finish pd vl width pat)).run s := by
  have h := afterAccess s cfg on
    (DecodePredCount pat width >>= modelGenerate pd (Sail.Int.toNatChecked (Int.ediv vl 8))
      (Sail.Int.toNatChecked (Int.ediv vl width)) (Sail.Int.toNatChecked (Int.ediv width 8)))
    (finish pd vl width pat)
    (fun t ht => finish_run pd vl width pat t (ht.symm ▸ cfg) (by rw [ht, len]) hw)
  exact h

end IsaWitness.Std.Forms.Sve.Ptrue
end
