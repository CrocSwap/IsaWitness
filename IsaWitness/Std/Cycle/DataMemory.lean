/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Kit.Translate.Internal.Equiv
public import IsaWitness.Std.Kit.Translate.Internal.View

/-!
# Data-memory backing (kernel-maintained)

The model's memory is a finite map: `PreSail.readByte` throws `OutOfMemoryRange` on an unbacked byte, a model error
that is not an architectural outcome (hardware would give an external abort). `DataMemoryBacked s` is the
kernel-maintained hypothesis that no EL0 data access from `s` reaches such a byte, stated against the translation
spec (`Translate.translate`) so that it is a property of the page tables and the backing store, not of any program:

* `cfg`: every VA selects a configuration the spec covers (`cfgAt`).
* `walkBacked`: every descriptor a data walk reads is backed RAM (not MMIO).
* `pageBacked`: every successful data translation lands in a fully backed, non-MMIO 4 KiB physical page inside the
  56-bit physical address space. (A whole page, not only the accessed bytes: crossing, 16-byte quantity and
  DC ZVA block accesses all stay inside the aligned 4 KiB page of an ok address.)
* `tablesProtected`: no successful EL0 data write lands in a page holding a descriptor that any walk reads; so EL0
  stores within the instruction leave every walk, and hence this predicate, unchanged. Hardware access-flag and
  dirty-state updates are allowed: they change only flag bits of a descriptor the walk itself read
  (`Translate.ArchFactsProof.walkUpdateIsFlags`), never an output address or table pointer.
* `littleEndian`: EL0 data accesses are little-endian (`SCTLR_ELx.E0E = 0`, as the model reads it).
-/

@[expose] public section

open Sail ArmFull IsaWitness.Std

namespace IsaWitness.Std.Cycle

/-- Backed RAM: a byte the model's memory holds, outside the MMIO pages. -/
def BackedRam (s : State) (a : Nat) : Prop := (s.mem.get? a).isSome ∧ Translate.isMMIO a = false

/-- The base of the 4 KiB physical page containing `pa`. -/
def pageBase (pa : Nat) : Nat := pa / 4096 * 4096

/-- **Data-memory backing** (kernel-maintained; S3 amendment, signed by Doug as option 1). -/
structure DataMemoryBacked (s : State) : Prop where
  cfg : ∀ va : BitVec 64, (Translate.cfgAt s va).isSome
  walkBacked : ∀ (va : BitVec 64) c, Translate.cfgAt s va = some c → ∀ a : Translate.Access, a.fetch = false →
    ∀ d ∈ (Translate.translate c (Translate.memOf s) a va).reads, ∀ i < 8, BackedRam s (d + i)
  pageBacked : ∀ (va : BitVec 64) c, Translate.cfgAt s va = some c → ∀ a : Translate.Access, a.fetch = false →
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) a va).alts, ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
      pageBase pa + 4096 ≤ 2 ^ 56 ∧ ∀ i < 4096, BackedRam s (pageBase pa + i)
  tablesProtected : ∀ (va : BitVec 64) c, Translate.cfgAt s va = some c → ∀ a : Translate.Access,
    a.fetch = false → a.write = true →
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) a va).alts, ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
    ∀ (va' : BitVec 64) c', Translate.cfgAt s va' = some c' → ∀ a' : Translate.Access,
    ∀ d ∈ (Translate.translate c' (Translate.memOf s) a' va').reads, pageBase (d + 7) ≠ pageBase pa ∧
      pageBase d ≠ pageBase pa
  littleEndian : ∀ k : AccessType, Translate.runVal (ArmFull.Functions.BigEndian k) s = some false

end IsaWitness.Std.Cycle
