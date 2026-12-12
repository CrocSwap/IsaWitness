/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultFrame
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import IsaWitness.Std.Arch.Fetch.FetchLocal
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A completed read chunk changes at most its descriptor, leaving all original
EL0 data PAs intact. -/
public theorem read_post_frame {s e t : State} {va : BitVec 64} {c : Cfg} {acc : Access}
    {n : Nat} {v : BitVec (n * 8)} (inv : TakenInv s e) (cfg : cfgAt s va = some c)
    (data : acc.fetch = false) (sep : DescDisjoint s)
    (post : ReadPost e (translate c (memOf e) acc va) c.ee n v t) :
    TakenInv s t ∧ ∀ q pa, el0ReadPA? s q = some pa → t.mem.get? pa = e.mem.get? pa := by
  have tags := Cycle.Proof.readPost_tags post
  obtain ⟨a, ha, _, _, _, _, _, _, mem, _⟩ := post
  constructor
  · cases hu : a.update with
    | none => rw [hu] at mem; exact takenInv_congr mem tags inv
    | some u => rw [hu] at mem; exact takenInv_update_at inv cfg ha hu tags mem
  · intro q pa addr
    rw [mem]
    apply applyUpdate_get?_outside
    intro u hu i hi
    obtain ⟨_, rd, _⟩ := ArchFacts.walkUpdateIsFlags _ _ _ _ a u ha hu
    rw [(takenInv_translate inv cfg acc).1, reads_acc_irrel c (memOf s) acc readAccess va data] at rd
    exact Ne.symm (sep q va c pa cfg addr u.addr rd i hi)
end IsaWitness.Std.Leak
