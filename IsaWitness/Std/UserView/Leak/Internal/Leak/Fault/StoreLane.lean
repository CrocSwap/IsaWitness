/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.Visible
import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatCore
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import IsaWitness.Std.Arch.Fetch.FetchLocal
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem inserted (m : _root_.Std.ExtHashMap Nat (BitVec 8)) (pa i : Nat)
    (f : Nat → BitVec 8) (n : Nat) (hi : i < n) :
    ((List.range n).foldl (fun m j => m.insert (pa + j) (f j)) m)[pa + i]? = some (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      _root_.Std.ExtHashMap.getElem?_insert]
    by_cases eq : n = i
    · simp [eq]
    · simp [eq, ih (by omega)]

private theorem prior_lane {s e : State} {va : BitVec 64} {c : Cfg} {acc : AccessDescriptor}
    {n : Nat} (inv : TakenInv s e) (cfg : cfgAt s va = some c) (store : StoreAcc acc)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (aligned : va.toNat % n = 0)
    {a : Alt} (ha : a ∈ (translate c (memOf e) (accessOf acc true) va).alts)
    {pa : Nat} {attrs : Attrs} {ng gp : Bool} (ok : a.outcome = .ok pa attrs ng gp)
    (i : Nat) (hi : i < n) : el0ReadPA? s (va + BitVec.ofNat 64 i) = some (pa + i) := by
  have data : (accessOf acc true).fetch = false := by
    rcases store.gpr with h | h <;> unfold accessOf <;> rw [h] <;> rfl
  obtain ⟨b, hb, eq⟩ := (takenInv_translate inv cfg _).2 a ha pa attrs ng gp ok
  have single : okResult (translate c (memOf s) (accessOf acc true) va) = some (pa, b.update) := by
    rcases dataTranslation_cases c (memOf s) _ va data with ⟨d, _, _, _, _, one, _⟩ | bad
    · rw [one, List.mem_singleton] at hb
      subst d
      obtain ⟨out, upd⟩ := b
      change out = _ at eq
      subst out
      unfold okResult
      rw [one]
    · obtain ⟨_, _, fail⟩ := bad b hb
      rw [fail] at eq
      cases eq
  obtain ⟨config, lane⟩ := translateLane width s va c _ cfg aligned pa _ single i hi
  have act : accessOf acc true = { fetch := false, read := false, write := true, aligned := true } := by
    unfold accessOf at *
    rw [store.read, store.write]
    rcases store.gpr with h | h <;> rw [h] <;> rfl
  rw [act] at lane
  obtain ⟨_, rd⟩ := FlatCore.okResult_write_read _ _ _ _ _ _ lane
  simp [el0ReadPA?, config, rd]
end IsaWitness.Std.Leak
