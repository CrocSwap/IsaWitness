/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
public import ArmFull.Fn.M0049

/-!
# The two halves of an atomic carry their own ordering mark

`MemAtomic` and `MemAtomicRCW` request the read with `relsc := false` and the write with
`acqsc := false`. So the logged read is marked exactly when the decoder says acquire, and the
logged write exactly when the decoder says release.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.Mem.Store.Atomic

/-- The half that reads is marked exactly when the decoder says acquire. -/
theorem read_mark (acc : AccessDescriptor) (g : acc.acctype = .AccessType_GPR)
    (q : acc.acqpc = false) (ordinary : IsaWitness.ReadKind.nt acc = false) :
    ∃ v, AccessDescriptor_to_Access_kind { acc with relsc := false } =
      .AK_explicit ⟨v, if acc.acqsc then .AS_rel_or_acq else .AS_normal⟩ := by
  have off : IsaWitness.ReadKind.nt { acc with relsc := false } = false := ordinary
  rw [IsaWitness.ReadKind.scalarKind { acc with relsc := false } g, off]
  refine ⟨(IsaWitness.ReadKind.scalar { acc with relsc := false }).variety, ?_⟩
  simp [IsaWitness.ReadKind.scalar, q]

/-- The half that writes is marked exactly when the decoder says release. -/
theorem write_mark (acc : AccessDescriptor) (g : acc.acctype = .AccessType_GPR)
    (q : acc.acqpc = false) (ordinary : IsaWitness.ReadKind.nt acc = false) :
    ∃ v, AccessDescriptor_to_Access_kind { acc with acqsc := false } =
      .AK_explicit ⟨v, if acc.relsc then .AS_rel_or_acq else .AS_normal⟩ := by
  have off : IsaWitness.ReadKind.nt { acc with acqsc := false } = false := ordinary
  rw [IsaWitness.ReadKind.scalarKind { acc with acqsc := false } g, off]
  refine ⟨(IsaWitness.ReadKind.scalar { acc with acqsc := false }).variety, ?_⟩
  simp [IsaWitness.ReadKind.scalar, q]

end IsaWitness.Std.Mem.Store.Atomic
