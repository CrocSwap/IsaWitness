/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.EntrySyncProjection
public import IsaWitness.Std.Release.Premises.SvcSyncEndEsr

/-! # D381/A40 EntryEndRegs: a successful cycle epilogue changes nothing projected, ESR included

From `SyncEnd s t` and `CycleEpilogueReady s`, at any level `t` keeps every banked 64-bit register (so `ESR_EL1`,
`ESR_EL2` and `Boundary.entryEsr`) and the level (`syncEnd_keeps_bank`). At a handling level, which is the case after
any exception entry, the user projection is unchanged too (`projRegs_of_syncEnd`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

/-- **EntryEndRegs.** -/
theorem entryEnd_regs {s t : State} (h : SyncEnd s t) (ready : CycleEpilogueReady s)
    (hel : s.regs.PSTATE.EL ≠ 0#2) :
    projRegs t = projRegs s ∧ t.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 ∧
      t.regs.PSTATE.EL = s.regs.PSTATE.EL ∧ Boundary.entryEsr t = Boundary.entryEsr s := by
  obtain ⟨hb, he⟩ := syncEnd_keeps_bank h ready
  exact ⟨projRegs_of_syncEnd h ready hel, hb, he, syncEnd_keeps_entryEsr h ready⟩

/-- At an entry receipt's level (`1`, `2` or `3`) the level premise of `entryEnd_regs` holds. -/
theorem entryEnd_regs_at {s t : State} {el : BitVec 2} (h : SyncEnd s t) (ready : CycleEpilogueReady s)
    (hs : s.regs.PSTATE.EL = el) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) :
    projRegs t = projRegs s ∧ t.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 ∧
      t.regs.PSTATE.EL = el ∧ Boundary.entryEsr t = Boundary.entryEsr s := by
  have h0 : s.regs.PSTATE.EL ≠ 0#2 := by
    rw [hs]; rcases hel with rfl | rfl | rfl <;> decide
  obtain ⟨a, b, c, d⟩ := entryEnd_regs h ready h0
  exact ⟨a, b, c.trans hs, d⟩

end
end IsaWitness.Std.Release
