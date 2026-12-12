/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.FetchAccRegs
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
public import IsaWitness.Std.Release.Premises.AsyncRun
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
public import IsaWitness.Std.Release.Premises.ResetRun
public import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import all IsaWitness.Std.Release.Premises.Defs
import all IsaWitness.Std.Cycle.Defs.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem IsaWitness.Std.Regime
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

def CodeBytesKept (s t : State) (c : Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4,
      t.mem.get? (pa + i) = s.mem.get? (pa + i)

variable {s t : State} {acc : AccessDescriptor} {c : Cfg}

theorem CodeBytesKept.updated (code : CodeBytesKept s t c acc)
    {alt : Alt} (ha : alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts)
    {pa a g p} (ok : alt.outcome = .ok pa a g p) (i : Nat) (hi : i < 4) :
    (applyUpdate c.ee t.mem alt.update).get? (pa + i) =
    (applyUpdate c.ee s.mem alt.update).get? (pa + i) :=
  Store.applyUpdate_get?_congr' _ _ _ _ _ (code alt ha pa a g p ok i hi)

theorem CodeBytesKept.word (code : CodeBytesKept s t c acc)
    {alt : Alt} (ha : alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts)
    {pa a g p} (ok : alt.outcome = .ok pa a g p) :
    readWordLE (applyUpdate c.ee t.mem alt.update) pa =
    readWordLE (applyUpdate c.ee s.mem alt.update) pa := by
  have eq := code.updated ha ok
  simp only [Std.ExtHashMap.get?_eq_getElem?] at eq
  have z := eq 0 (by decide)
  rw [Nat.add_zero] at z
  simp only [readWordLE, Std.ExtHashMap.getD_eq_getD_getElem?, z, eq 1 (by decide),
    eq 2 (by decide), eq 3 (by decide)]

theorem RunPremises.of_local_change (h : RunPremises s c acc) (regs : t.regs = s.regs)
    (kept : WalkBytesKept s t s.regs._PC acc c) (code : CodeBytesKept s t c acc) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a := by
  apply h.exists_of_walk_kept regs kept
  intro alt ha pa a g p ok i hi
  rw [code.updated ha ok i hi]
  cases h.tr with
  | mapped _ _ allOk =>
    obtain ⟨_, _, _, _, out, _, _, bytes⟩ := allOk alt ha
    rw [ok] at out
    cases out
    exact bytes i hi
  | fault _ _ _ _ allFault => rw [allFault alt ha] at ok; cases ok

end
end IsaWitness.Std.Release

