/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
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
      simpa [el0ReadByte?, cfg, ok, need, ram] using hAS.applyUpdate_get?_outside c.ee s.mem u pa
        away

end IsaWitness.Release.Instruction.Atomic
