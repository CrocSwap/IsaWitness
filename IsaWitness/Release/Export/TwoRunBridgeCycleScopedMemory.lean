/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunBridgeCycleMemoryCover

/-! D2929/D2930/D2934: Scoped data-memory backing (`ScopedDataMemoryBacked P`) and scoped
`OsMaintainedPremisesOn P` for cards whose memory footprint is statically bounded to a
VA predicate `P : BitVec 64 → Prop` (ordinary VMAs only; zero `[vvar]`/`[vdso]` claim).

`tablesProtected` (`pages.disj`) and `littleEndian` remain universal (discharged with zero
new premises via `MemoryCover.tablesProtected_of_readDescDisjoint` and
`MemoryCover.littleEndian_of_vhe_e0e`). Upper-half (`va[55] = 1`) walks and data translations
are discharged automatically via `MemoryCover.upper_e0pd` / `upper_walk_empty` / `upper_alts_fault`.
`DataMemoryBacked s` is recovered at `P := fun _ => True`. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Bridge.Cycle
open ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.Bridge.Cycle.MemoryCover
set_option autoImplicit false

/-- Scoped sibling of `IsaWitness.Std.Cycle.DataMemoryBacked`:
only `walkBacked` and `pageBacked` are guarded by `P : BitVec 64 → Prop`. -/
structure ScopedDataMemoryBacked (P : BitVec 64 → Prop) (s : State) : Prop where
  cfg : ∀ va : BitVec 64, (Translate.cfgAt s va).isSome
  walkBacked : ∀ (va : BitVec 64) c, P va → Translate.cfgAt s va = some c →
    ∀ a : Translate.Access, a.fetch = false →
    ∀ d ∈ (Translate.translate c (Translate.memOf s) a va).reads,
      ∀ i < 8, BackedRam s (d + i)
  pageBacked : ∀ (va : BitVec 64) c, P va → Translate.cfgAt s va = some c →
    ∀ a : Translate.Access, a.fetch = false →
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) a va).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
      pageBase pa + 4096 ≤ 2 ^ 56 ∧ ∀ i < 4096, BackedRam s (pageBase pa + i)
  tablesProtected : ∀ (va : BitVec 64) c, Translate.cfgAt s va = some c →
    ∀ a : Translate.Access, a.fetch = false → a.write = true →
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) a va).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
    ∀ (va' : BitVec 64) c', Translate.cfgAt s va' = some c' →
    ∀ a' : Translate.Access,
    ∀ d ∈ (Translate.translate c' (Translate.memOf s) a' va').reads,
      pageBase (d + 7) ≠ pageBase pa ∧ pageBase d ≠ pageBase pa
  littleEndian : ∀ k : AccessType, Translate.runVal (ArmFull.Functions.BigEndian k) s = some false

theorem ScopedDataMemoryBacked.ofDataMemoryBacked {P : BitVec 64 → Prop} {s : State}
    (h : DataMemoryBacked s) : ScopedDataMemoryBacked P s where
  cfg := h.cfg
  walkBacked := fun va c _ hc a hf d hd i hi => h.walkBacked va c hc a hf d hd i hi
  pageBacked := fun va c _ hc a hf alt halt pa attrs nG gp hok =>
    h.pageBacked va c hc a hf alt halt pa attrs nG gp hok
  tablesProtected := h.tablesProtected
  littleEndian := h.littleEndian

/-- Scoped sibling of `IsaWitness.Std.Release.OsMaintainedPremises` carrying
`ScopedDataMemoryBacked P` instead of universal `DataMemoryBacked`. -/
structure OsMaintainedPremisesOn (P : BitVec 64 → Prop) (s : State) : Prop where
  software : KernelMaintainedCfg s.regs
  debugOff : Debug.Off s
  catchQuiet : Exception.CatchQuiet s
  cycleReady : CycleReady s.regs
  syncCfg : UserView.CycleSynchronousEntryConfig s.regs
  memCfg : Mem.Store.MemPremises s
  pmuUserOff : PerfUserAccessOff s
  noStep : s.regs.PSTATE.SS = 0#1
  dataBacked : ScopedDataMemoryBacked P s

/-- Fetch-walk backing over an arbitrary code VA predicate `Rx`. -/
def FetchBackedScope (Rx : BitVec 64 → Prop) (u : State) : Prop :=
  ∀ va, Rx va → ∀ c, Translate.cfgAt u va = some c →
    ∀ a ∈ (Translate.translate c (Translate.memOf u)
      { fetch := true, read := true, write := false, aligned := true } va).reads,
    ∀ i, i < 8 → (u.mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false

end IsaWitness.Release.Export.Bridge.Cycle
end
