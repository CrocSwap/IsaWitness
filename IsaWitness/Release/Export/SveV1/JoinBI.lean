/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.BI
public import IsaWitness.Release.Export.SveV1.Libc
public import IsaWitness.Release.Export.SveV1.B
public import IsaWitness.ModelIface.Step.Export.SveV1.M

public section
namespace IsaWitness.Std.SveV1.Libc
open IsaWitness.ModelIface.Model IsaWitness.Std.Leak
set_option autoImplicit false

/-- Byte suppliers for the immediate forms in the resolved libc paths. -/
structure Transfers : Prop where
  load : LoadFactsBI dataVATraceV3
  store : StoreFactsBI dataVATraceV3
  readFault : LoadTraceFactsBI dataVATraceV3
  writeFault : StoreTraceFactsBI dataVATraceV3

theorem liveKey {pc : Nat} {w : BitVec 32} {k : DeltaKey}
    (site : (pc, w, k) ∈ sites) :
    k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at site
  rcases site with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  all_goals simp

end IsaWitness.Std.SveV1.Libc
