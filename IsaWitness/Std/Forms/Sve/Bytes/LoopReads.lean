/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Reads
public import IsaWitness.Std.Forms.Sve.Bytes.Load
public import IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import IsaWitness.Std.Kit.SimdVectorStore

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

private theorem walk_reads {β : Type} (step : Nat → β → (β → Prog) → Prog) (finish : β → Prog)
    (last : ∀ b, (finish b).Reads reads)
    (next : ∀ i b k, (∀ a, (k a : Prog).Reads reads) → (step i b k).Reads reads)
    (n i : Nat) (b : β) : (walk step finish n i b).Reads reads := by
  induction n generalizing i b with
  | zero => exact last b
  | succ n ih => exact next _ _ _ (ih (i+1))

theorem load_reads {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl) :
    (load mask zt lanes addr acc data result).Reads reads := by
  unfold load
  apply walk_reads
  · intro b
    apply setup_reads
    exact SimdReg.storeWith_reads zt (zLoc zt) (fun _ => b.2) (fun _ => vl)
      (by intro r s h; rfl) (by intro r s h; rfl)
  intro i b k ih
  unfold loadStep
  split
  · exact .call (by intros; rfl) fun _ => ih _
  · exact ih _

theorem store_reads {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) :
    (store mask src w lanes addr acc).Reads reads := by
  unfold store
  apply walk_reads _ _ (fun _ => .done)
  intro i b k ih
  unfold storeStep
  split
  · exact .call (by intros; rfl) ih
  · exact ih _

end IsaWitness.Std.Forms.Sve.Bytes
end
