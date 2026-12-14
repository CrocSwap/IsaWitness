/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.Cycle.Export.L6ReadMap

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.L6.L3A (ReadDescDisjoint okResult_some)
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.L6.L4B
set_option autoImplicit false


variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [hSL : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

omit hSL in
include hAS in
theorem el0ReadByte_of_pa {s : State} {x : BitVec 64} {pa : Nat}
    (sep : ReadDescDisjoint s) (addr : el0ReadPA? s x = some pa) (ram : isMMIO pa = false) :
    el0ReadByte? s x = s.mem.get? pa := by
  cases cfg : cfgAt s x with
  | none => simp [el0ReadPA?, cfg] at addr
  | some c =>
    cases ok : okResult (translate c (memOf s) Release.readAccess x) with
    | none =>
      unfold Release.readAccess at ok
      simp [el0ReadPA?, cfg, ok] at addr
    | some pair =>
      obtain ⟨p, u⟩ := pair
      have eq : p = pa := by
        unfold Release.readAccess at ok
        simpa [el0ReadPA?, cfg, ok] using addr
      subst p
      have away : OutsideLeafWrite u pa := by
        intro w hw i hi
        obtain ⟨a, ng, gp, one⟩ := okResult_some ok
        have mem : (⟨.ok pa a ng gp, u⟩ : Alt) ∈
            (translate c (memOf s) Release.readAccess x).alts := by
          rw [one]; exact List.mem_singleton_self _
        obtain ⟨_, rd, _⟩ := hAS.walkUpdateIsFlags _ _ _ _ _ w mem hw
        exact Ne.symm (sep _ x c _ cfg addr w.addr rd i hi)
      unfold Release.readAccess at ok
      simpa [el0ReadByte?, cfg, ok, need, ram] using applyUpdate_get?_outside c.ee s.mem u pa away

include hAS hSL in
theorem atomicOld_bytes {n : Nat} {va : BitVec 64} {acc : AccessDescriptor}
    {s t : State} {cmp op old : BitVec (8*n)} {c : Cfg}
    (cfg : cfgAt s va = some c) (gpr : acc.acctype = .AccessType_GPR)
    (sep : ReadDescDisjoint s) (post : Atomic.AtomicPost c va acc cmp op s old t)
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
    obtain ⟨_, rd, _⟩ := hAS.walkUpdateIsFlags c (memOf s) (accessOf acc true) va alt u ha hu
    rw [hSL.reads_acc_irrel c (memOf s) (accessOf acc true) Release.readAccess va data] at rd
    exact Ne.symm (sep _ va c _ cfg addr u.addr rd j hj)
  rw [el0ReadByte_of_pa sep addr ram]
  exact (applyUpdate_get?_outside c.ee s.mem alt.update (pa + i) away).symm.trans (vals i hi)


end IsaWitness.Release.L6.L4B
