/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Footprint
import all IsaWitness.Std.Forms.Sve.Bytes.Footprint
public import IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import IsaWitness.Std.Kit.LoadStore.SIMDFPReads
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Base.Schema.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open LdstKit Mem

private theorem vec {r t : Regs} (h : Agree reads r t) : Agree vectorMemoryReads r t :=
  fun l hl => h l (List.mem_append_left _ hl)

theorem descriptor_reads (op : MemOp) (tag : Bool) {k : AccessDescriptor → Prog}
    (tail : ∀ d, (k d).Reads reads) :
    (accSVEProgV2 op false true tag k).Reads reads := by
  refine .choose fun seed => ?_
  have asimd := vector_descriptor_reads op false tag (fun _ => .done) (fun _ => .done)
  cases asimd with
  | choose h =>
    cases h seed with
    | skip sites rest =>
      cases rest with
      | peek descriptor _ =>
        refine .skip (fun r t a => sites r t (vec a)) (.peek ?_ tail)
        intro r t a
        unfold accSVEV2
        rw [descriptor r t (vec a)]

private theorem aligned {k : Prog} (h : k.Reads reads) : (spCheckProg k).Reads reads := by
  have prior := vectorBase_reads 31#5 (fun _ => .done) (fun _ => .done)
  simp only [baseProg, show (31#5).toNat = 31 by decide, ite_true, spCheckProg] at prior
  cases prior with
  | bump a =>
    cases a with
    | skip sites b =>
      cases b with
      | test cond _ _ =>
        exact .bump (.skip (fun r t ag => sites r t (vec ag))
          (.test (fun r t ag => cond r t (vec ag)) (.call (by intros; rfl) (fun _ => h)) h))

theorem select_reads (rn : BitVec 5) (active : Bool) {idle fetch : Prog}
    (a : idle.Reads reads) (b : fetch.Reads reads) : (selectBase rn active idle fetch).Reads reads := by
  unfold selectBase
  split
  · split
    · exact .choose fun check => by split; exact aligned a; exact a
    · exact a
  · split
    · exact aligned b
    · exact b

end IsaWitness.Std.Forms.Sve.Bytes
end
