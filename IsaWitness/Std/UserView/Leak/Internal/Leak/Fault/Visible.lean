/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import IsaWitness.Std.Arch.Fetch.FetchLocal
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem before_read {s t : State} (inv : TakenInv s t) {q : BitVec 64} {c : Cfg}
    (cfg : cfgAt s q = some c) {pa : Nat} {u : Option LeafUpdate}
    (ok : okResult (translate c (memOf t) readAccess q) = some (pa, u)) :
    ∃ v, okResult (translate c (memOf s) readAccess q) = some (pa, v) := by
  obtain ⟨x, y, z, one⟩ := okResult_singleton _ pa u ok
  obtain ⟨a, ha, eq⟩ := (takenInv_translate inv cfg readAccess).2
    ⟨.ok pa x y z, u⟩ (by rw [one]; exact List.mem_singleton_self _) pa x y z rfl
  rcases dataTranslation_cases c (memOf s) readAccess q rfl with ⟨b, _, _, _, _, one', _⟩ | bad
  · rw [one', List.mem_singleton] at ha
    subst b
    obtain ⟨out, upd⟩ := a
    change out = _ at eq
    subst out
    exact ⟨upd, by unfold okResult; rw [one']⟩
  · obtain ⟨_, _, fail⟩ := bad a ha
    rw [fail] at eq
    cases eq

private theorem outside_read {s t : State} (inv : TakenInv s t) (sep : DescDisjoint s)
    {q : BitVec 64} {c : Cfg} (cfg : cfgAt s q = some c) {pa : Nat}
    (addr : el0ReadPA? s q = some pa) {u : Option LeafUpdate}
    (ok : okResult (translate c (memOf t) readAccess q) = some (pa, u)) :
    OutsideLeafWrite u pa := by
  obtain ⟨x, y, z, one⟩ := okResult_singleton _ pa u ok
  intro v hv i hi
  obtain ⟨_, mem, _⟩ := ArchFacts.walkUpdateIsFlags c (memOf t) readAccess q
    ⟨.ok pa x y z, u⟩ v (by rw [one]; exact List.mem_singleton_self _) hv
  rw [(takenInv_translate inv cfg readAccess).1] at mem
  exact Ne.symm (sep q q c pa cfg addr v.addr mem i hi)

/-- A byte visible after a taken path uses the same PA as before, and neither
view's AF update changes that byte. The configuration is needed only at q. -/
public theorem visible_after_taken {s t : State} (inv : TakenInv s { t with tags := s.tags }) (sep : DescDisjoint s)
    {q : BitVec 64} (same : cfgAt t q = cfgAt s q) {b : BitVec 8}
    (seen : el0ReadByte? t q = some b) :
    ∃ pa, el0ReadPA? s q = some pa ∧ t.mem.get? pa = some b ∧
      el0ReadByte? s q = s.mem.get? pa := by
  cases cfg : cfgAt s q with
  | none => simp [el0ReadByte?, same, cfg] at seen
  | some c =>
    have cfg' := same.trans cfg
    cases ok : okResult (translate c (memOf t) readAccess q) with
    | none =>
      unfold readAccess at ok
      simp [el0ReadByte?, cfg', ok] at seen
    | some pair =>
      obtain ⟨pa, u⟩ := pair
      obtain ⟨v, old⟩ := before_read inv cfg ok
      obtain ⟨ram, found⟩ := readByte_closed t q c pa u cfg' ok seen
      have addr : el0ReadPA? s q = some pa := by
        unfold readAccess at old
        simp [el0ReadPA?, cfg, old]
      refine ⟨pa, addr, ?_, ?_⟩
      · exact (applyUpdate_get?_outside c.ee t.mem u pa (outside_read inv sep cfg addr ok)).symm.trans found
      · have away := outside_read (takenInv_refl s) sep cfg addr old
        unfold readAccess at old
        simpa [el0ReadByte?, cfg, old, need, ram] using applyUpdate_get?_outside c.ee s.mem v pa away
end IsaWitness.Std.Leak
