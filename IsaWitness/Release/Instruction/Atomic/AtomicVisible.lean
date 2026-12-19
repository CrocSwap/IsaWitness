/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.ReadBytePA
public import IsaWitness.Cycle.Export.UserAtomicStore

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.Mem.Store
open IsaWitness.Cycle.Proof.User.Translation (ReadPAInjOn ReadDescDisjoint
  before_data okResult_some)
namespace IsaWitness.Release.Instruction.Atomic
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

include hAS in
private theorem outside_read {s t : State} (inv : TakenInv s t)
    (sep : ReadDescDisjoint s)
    {q : BitVec 64} {c : Cfg} (cfg : cfgAt s q = some c) {pa : Nat}
    (addr : el0ReadPA? s q = some pa) {u : Option LeafUpdate}
    (ok : okResult (translate c (memOf t) Release.readAccess q) = some (pa, u)) :
    OutsideLeafWrite u pa := by
  obtain ⟨x, y, z, one⟩ := okResult_some ok
  intro v hv i hi
  obtain ⟨_, mem, _⟩ := hAS.walkUpdateIsFlags c (memOf t)
    Release.readAccess q
    ⟨.ok pa x y z, u⟩ v (by rw [one]; exact List.mem_singleton_self _) hv
  rw [(takenInv_translate' inv cfg Release.readAccess).1] at mem
  exact Ne.symm (sep q q c pa cfg addr v.addr mem i hi)

/- A byte visible after a taken path uses the same PA as before, and neither
view's AF update changes that byte. The configuration is needed only at q. -/
include hAS in
theorem visible_after_taken {s t : State} (inv : TakenInv s { t with tags := s.tags })
    (sep : ReadDescDisjoint s)
    {q : BitVec 64} (same : cfgAt t q = cfgAt s q) {b : BitVec 8}
    (seen : el0ReadByte? t q = some b) :
    ∃ pa, el0ReadPA? s q = some pa ∧ t.mem.get? pa = some b ∧
      el0ReadByte? s q = s.mem.get? pa := by
  cases cfg : cfgAt s q with
  | none => simp [el0ReadByte?, same, cfg] at seen
  | some c =>
    have cfg' := same.trans cfg
    cases ok : okResult (translate c (memOf t) Release.readAccess q) with
    | none =>
      unfold Release.readAccess at ok
      simp [el0ReadByte?, cfg', ok] at seen
    | some pair =>
      obtain ⟨pa, u⟩ := pair
      obtain ⟨v, old⟩ := before_data inv Release.readAccess rfl cfg ok
      have pair : isMMIO pa = false ∧ (applyUpdate c.ee t.mem u).get? pa = some b := by
        unfold Release.readAccess at ok
        cases device : isMMIO pa
        · exact ⟨rfl, by simpa [el0ReadByte?, cfg', ok, need, device] using seen⟩
        · simp [el0ReadByte?, cfg', ok, need, device] at seen
      obtain ⟨ram, found⟩ := pair
      have addr : el0ReadPA? s q = some pa := by
        unfold Release.readAccess at old
        simp [el0ReadPA?, cfg, old]
      refine ⟨pa, addr, ?_, ?_⟩
      · exact (hAS.applyUpdate_get?_outside c.ee t.mem u pa (outside_read inv sep cfg addr
        ok)).symm.trans
          found
      · exact el0ReadByte_of_pa sep addr ram

end IsaWitness.Release.Instruction.Atomic
