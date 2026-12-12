/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.Visible
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Arch.Fetch.FetchLocal
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Even an optional AF/DBM write on the faulting walk leaves every original
data PA alone. The preceding path may already have written data bytes. -/
public theorem fault_update_frame {s e t : State} (inv : TakenInv s e) (sep : DescDisjoint s)
    {va : BitVec 64} {c : Cfg} (cfg : cfgAt s va = some c)
    {acc : Access} (data : acc.fetch = false) {a : Alt}
    (ha : a ∈ (translate c (memOf e) acc va).alts)
    (mem : t.mem = applyUpdate c.ee e.mem a.update)
    {q : BitVec 64} (same : cfgAt t q = cfgAt s q) {b : BitVec 8}
    (seen : el0ReadByte? t q = some b) :
    ∃ pa, el0ReadPA? s q = some pa ∧ e.mem.get? pa = some b ∧
      el0ReadByte? s q = s.mem.get? pa := by
  have final : TakenInv s { t with tags := s.tags } := by
    cases hu : a.update with
    | none =>
      rw [hu] at mem
      exact takenInv_congr mem inv.1.symm inv
    | some u =>
      rw [hu] at mem
      exact takenInv_update_at inv cfg ha hu inv.1.symm mem
  obtain ⟨pa, addr, value, old⟩ := visible_after_taken final sep same seen
  refine ⟨pa, addr, ?_, old⟩
  have away : OutsideLeafWrite a.update pa := by
    intro u hu i hi
    obtain ⟨_, rd, _⟩ := ArchFacts.walkUpdateIsFlags c (memOf e) acc va a u ha hu
    rw [(takenInv_translate inv cfg acc).1, reads_acc_irrel c (memOf s) acc readAccess va data] at rd
    exact Ne.symm (sep q va c pa cfg addr u.addr rd i hi)
  rw [mem] at value
  exact (applyUpdate_get?_outside c.ee e.mem a.update pa away).symm.trans value
end IsaWitness.Std.Leak
