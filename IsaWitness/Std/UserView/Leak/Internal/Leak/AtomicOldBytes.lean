/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutDoneRW
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultFrame
public import IsaWitness.Std.Arch.Memory.Internal.AtomicCalls
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.Visible
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
public section

theorem el0ReadByte_of_pa {s : State} {x : BitVec 64} {pa : Nat}
    (sep : DescDisjoint s) (addr : el0ReadPA? s x = some pa) (ram : isMMIO pa = false) :
    el0ReadByte? s x = s.mem.get? pa := by
  cases cfg : cfgAt s x with
  | none => simp [el0ReadPA?, cfg] at addr
  | some c =>
    cases ok : okResult (translate c (memOf s) readAccess x) with
    | none =>
      unfold readAccess at ok
      simp [el0ReadPA?, cfg, ok] at addr
    | some pair =>
      obtain ⟨p, u⟩ := pair
      have eq : p = pa := by
        unfold readAccess at ok
        simpa [el0ReadPA?, cfg, ok] using addr
      subst p
      have away := outside_read (takenInv_refl s) sep cfg addr ok
      unfold readAccess at ok
      simpa [el0ReadByte?, cfg, ok, need, ram] using applyUpdate_get?_outside c.ee s.mem u pa away

theorem atomicOld_bytes {n : Nat} {va : BitVec 64} {acc : AccessDescriptor}
    {s t : State} {cmp op old : BitVec (8*n)} {c : Cfg}
    (cfg : cfgAt s va = some c) (gpr : acc.acctype = .AccessType_GPR)
    (sep : DescDisjoint s) (post : Atomic.AtomicPost c va acc cmp op s old t)
    (lanes : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < n, isMMIO (pa + i) = false ∧
        el0ReadPA? s (va + BitVec.ofNat 64 i) = some (pa + i)) :
    ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (old.extractLsb' (8 * i) 8) := by
  obtain ⟨alt, ha, pa, attrs, ng, gp, ok, vals, _⟩ := post
  have data : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  intro i hi
  obtain ⟨ram, addr⟩ := lanes alt ha pa attrs ng gp ok i hi
  have away : OutsideLeafWrite alt.update (pa + i) := by
    intro u hu j hj
    obtain ⟨_, rd, _⟩ := ArchFacts.walkUpdateIsFlags c (memOf s) (accessOf acc true) va alt u ha hu
    rw [reads_acc_irrel c (memOf s) (accessOf acc true) readAccess va data] at rd
    exact Ne.symm (sep _ va c _ cfg addr u.addr rd j hj)
  rw [el0ReadByte_of_pa sep addr ram]
  exact (applyUpdate_get?_outside c.ee s.mem alt.update (pa + i) away).symm.trans (vals i hi)


end
end IsaWitness.Std.Leak

