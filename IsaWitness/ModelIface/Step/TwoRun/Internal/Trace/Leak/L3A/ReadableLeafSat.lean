/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private def readable (x : BitVec 64) : Bool :=
  match cfgAt start x with
  | none => false
  | some c =>
    !c.vaOutOfRange readAccess x &&
      match (c.walkFrom (fun a => (lookup a).getD 0) x 4 c.startLevel c.tableBase0 {}).2 with
      | .ok (_, _, d, t) => (c.el0Perms t d.toNat).r
      | .error _ => false

private theorem checked : ∀ i : Fin 4, readable (BitVec.ofNat 64 i.val) = true := by
  decide +kernel

/-- The GB10 mapped state has an aligned PC and a successful readable walk at every byte. -/
theorem readable_leaf_sat :
    ∃ s : State, s = start ∧ s.regs._PC = 0#64 ∧
      ∀ i : Fin 4, let x := s.regs._PC + BitVec.ofNat 64 i.val
        ReadableLeaf s x ∧ ∃ c, cfgAt s x = some c ∧
          ∃ l a d t, (c.walkFrom (memOf s) x 4 c.startLevel c.tableBase0 {}).2 = .ok (l,a,d,t) := by
  have pc : start.regs._PC = 0#64 := rfl
  refine ⟨start, rfl, pc, ?_⟩
  intro i
  dsimp only
  rw [pc, BitVec.zero_add]
  have h := checked i
  unfold readable at h
  split at h
  · cases h
  rename_i c hc
  obtain ⟨valid, leaf⟩ := Bool.and_eq_true_iff.mp h
  rw [← start_mem] at leaf
  constructor
  · intro c' hc'
    rw [hc] at hc'
    cases hc'
    refine ⟨by simpa using valid, ?_⟩
    intro reads l a d t hw
    rw [hw] at leaf
    exact leaf
  · refine ⟨c, hc, ?_⟩
    split at leaf
    · rename_i l a d t hw
      exact ⟨l, a, d, t, hw⟩
    · cases leaf

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
