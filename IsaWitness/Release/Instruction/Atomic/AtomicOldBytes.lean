/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic
public import IsaWitness.Release.Instruction.Atomic.ReadBytePA
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.Cycle.Export.UserReadMap

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint okResult_some)
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Instruction.Atomic
set_option autoImplicit false


variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [hSL : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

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


end IsaWitness.Release.Instruction.Atomic
