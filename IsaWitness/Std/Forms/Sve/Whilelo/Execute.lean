/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Finish
public import IsaWitness.Std.Forms.Sve.Access
import all IsaWitness.Std.Forms.Sve.Whilelo.Model
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Whilelo.Loop
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open SimdAccess SimdLength SveAccess
set_option maxRecDepth 12000

theorem execute_run (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl)
    (hw : w ∈ [8,16,32,64]) (hr : r = 32 ∨ r = 64)
    (on : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true) :
    execute_WHILELO_P_P_RR__ vl pd.val w rm.toNat rn.toNat .Cmp_LT r true s =
      (checkSVE (finish pd vl w r rn rm)).run s := by
  exact afterAccess s cfg on (modelFinish pd vl w r rn rm) (finish pd vl w r rn rm)
    (fun t ht => finish_run pd vl w r rn rm t (ht.symm ▸ cfg) (by rw [ht, len]) hw hr)

end IsaWitness.Std.Forms.Sve.Whilelo
end
