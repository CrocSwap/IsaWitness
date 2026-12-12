/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
public import IsaWitness.Std.Forms.Sve.Bytes.LoopReads
import IsaWitness.Std.Forms.Sve.Bytes.DescriptorReads
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import IsaWitness.Std.Kit.SveAccess.Reads
import IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Base.Schema.Defs

public section
namespace IsaWitness.Std.Forms.Sve.St1bBi
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

open SimdAccess SimdLength SveAccess

private theorem finish_reads (x : Fields) (vl : Nat) : (finish x vl).Reads reads := by
  unfold finish
  refine .choose fun b => setup_reads (.peek (p_reads _ _) fun mask =>
    .choose fun init => ?_)
  unfold access
  apply descriptor_reads
  intro d
  have body (ptr : BitVec 64) (src : BitVec vl) : (transfer x mask d ptr src).Reads reads :=
    store_reads _ _ _ _ _ _
  exact select_reads _ _ (body b init) (.peek (base_reads x.rn) fun ptr =>
    setup_reads (.peek (z_reads (zt x) vl) (body ptr)))

theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads reads := by
  unfold body withVL
  apply setup_reads
  apply Prog.Reads.peek
  · intro r r' h
    exact congrArg Int.toNat (SimdReg.lengthAt_reads allAccess allLength r r' h)
  intro vl
  unfold gate testRegs
  apply Prog.Reads.test
  · intro s t agrees
    have feature := agree_features agrees (allAccess _ (by decide))
    simp only [enabled, featureAt_congr feature]
  · exact EodCases.eodW_reads allBti _ (checkSVE_reads allAccess (finish_reads _ _))
  · exact EodCases.eodW_reads allBti _ (.raise (by intros; rfl))

end IsaWitness.Std.Forms.Sve.St1bBi
end
