/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.WalkFold
public import IsaWitness.Std.Release.Premises.AsyncMaintained
public import IsaWitness.Std.Release.Premises.AsyncCode
import all IsaWitness.Std.Release.Premises.AsyncCode
import all IsaWitness.Std.Release.Premises.AsyncRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

variable {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}

theorem L1CycleStartPremises357S.of_disjoint_writes {inv : InventoryWitnesses}
    (h : L1CycleStartPremises357S inv s c acc) (regs : t.regs = s.regs)
    {ws : List (Nat × BitVec 8)} (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (desc : ∀ w ∈ ws, ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      ∀ i < 8, w.1 ≠ a + i)
    (code : ∀ w ∈ ws, ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i)
    (dbg : Debug.Off t) (ram : DataMemoryBacked t) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S inv t c a :=
  h.of_local_memory regs (.of_fold mem desc) (.of_fold mem code) dbg ram

end
end IsaWitness.Std.Release

