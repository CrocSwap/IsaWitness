/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ReadKind

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.ReadKind
set_option autoImplicit false

/-- The two tuple tables preserve priority even for overlapping flags. -/
private theorem priority (e a z pc ar : Bool) :
    (⟨match (e, a, z) with
       | (true, _, _) => .AV_exclusive
       | (false, true, true) => .AV_atomic_rmw_noret
       | (false, true, false) => .AV_atomic_rmw
       | (false, false, _) => .AV_plain,
      match (pc, ar) with
       | (true, _) => .AS_acq_rcpc
       | (false, true) => .AS_rel_or_acq
       | (false, false) => .AS_normal⟩ : Explicit_access_kind) =
    ⟨if e then .AV_exclusive else
       if a then (if z then .AV_atomic_rmw_noret else .AV_atomic_rmw) else .AV_plain,
     if pc then .AS_acq_rcpc else if ar then .AS_rel_or_acq else .AS_normal⟩ := by
  cases e <;> cases a <;> cases z <;> cases pc <;> cases ar <;> rfl

theorem view (d : AccessDescriptor) :
    AccessDescriptor_to_Access_kind d = selected d (nt d) := by
  rcases d with ⟨t, _, _, ac, pc, rel, _, e, a, _, n, r, _, _, _, _, _, _, _, _, _, _, _, _,
    mops, _, _, _, _, _, _, _, _, z⟩
  have hp := priority e a z pc (ac || rel)
  cases t <;> try rfl
  all_goals
    cases n <;> cases r <;> cases mops <;> cases e <;> cases a <;>
      first | rfl | exact congrArg Access_kind.AK_explicit hp

theorem notWalk (d : AccessDescriptor) (h : d.acctype ≠ .AccessType_TTW) (u : Unit) :
    AccessDescriptor_to_Access_kind d ≠ .AK_ttw u := by
  rw [view]
  cases nt d <;> rcases d with ⟨t⟩ <;> cases t <;>
    first | exact (h rfl).elim | intro e; cases e

theorem scalarKind (d : AccessDescriptor) (h : d.acctype = .AccessType_GPR) :
    AccessDescriptor_to_Access_kind d =
      if nt d then .AK_arch (.SAcc_NT_GPR ()) else .AK_explicit (scalar d) := by
  rw [view]
  rcases d with ⟨t⟩
  change t = _ at h
  subst t
  rfl

theorem sve (d : AccessDescriptor) (h : d.acctype = .AccessType_SVE) :
    AccessDescriptor_to_Access_kind d =
      .AK_arch (if nt d then .SAcc_NT_SVE d.streamingsve else .SAcc_SVE d.streamingsve) := by
  rw [view]
  rcases d with ⟨t⟩
  change t = _ at h
  subst t
  rfl

theorem protectedKind (d : AccessDescriptor)
    (h : d.read = false ∨ d.mops = true ∨ d.exclusive = true ∨ d.atomicop = true) :
    AccessDescriptor_to_Access_kind d =
      AccessDescriptor_to_Access_kind { d with nontemporal := false } := by
  have off : nt d = false := by
    rcases h with h | h | h | h <;> simp [nt, h]
  rw [view, off, view]
  rcases d with ⟨t⟩
  cases t <;> rfl

end IsaWitness.ReadKind
