/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitMemDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.ModelIface.Arch.Export.SvebReadPlan
public import IsaWitness.ModelIface.Arch.Export.UserReadFrame
public import IsaWitness.ModelIface.Arch.Export.UserReadRegs
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.ReadReadyView
public import IsaWitness.Release.Export.SvebLdp
public import IsaWitness.Release.Export.SvebLdpReadDefs

/-!
# `Release.Export.KitMem`: the card's memory view with own writes (D1999; kit L3.7)

Beyond the flag-only memory view (`PlannedReadPost`, `SvebCycleTaken.cycle_taken`): a store's
post (`PlannedWritePost`, the write twin of `PlannedReadPost`, produced by the store kit) and the
card's invariant `OwnWritesView` (CardFrame rev 2's `CardOwnWrites = W ∪ StackScratch`, Doug
21:05Z): from the card's entry, every low EL0-readable byte outside the own-write set is
unchanged. Loads, ALU and branches keep it (`ownWrites_flag`); stores whose footprint is inside the
set keep it (`ownWrites_store`), under no aliasing and no descriptor self-hit (`WriteNoAlias`,
reviewer-3 A1-A3); a later load reads the stored bytes (`store_readback`).

**Tag convention (D2473).** `InFoot` is the footprint MODULO THE TBI TAG (`TagEq`: equal after
clearing bits 63:56; bit 55 kept): a tagged twin of a written byte is in the footprint. So
`WriteNoAlias` A1 is satisfiable under `TBI0 = 1` (Linux EL0's default; the exact form,
`WriteNoAliasX`, is not), and the frames below do not claim tagged twins unchanged. At
`TBI0 = 0` a nonzero tag is non-canonical and unreadable, so the convention drops only
unreadable addresses. `InFootX` is the exact footprint (for writability and exact-VA facts);
on `Untagged` addresses the two agree (`inFoot_iff_inFootX`). Inclusion-defined address sets are
tag-closed with `TagClosed`, exclusion-defined ones tag-interior with `TagInterior`.
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.KitMem
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

/-- An untagged address is low. -/
theorem Untagged.low {x : BitVec 64} (h : Untagged x) : x.getLsbD 55 = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow h

end IsaWitness.Release.Export.KitMem
end
