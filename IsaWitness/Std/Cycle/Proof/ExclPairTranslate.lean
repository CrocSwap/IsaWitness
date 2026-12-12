/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ReadErrorBase
public import IsaWitness.Std.Arch.Memory.Internal.StorePair
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Std.Kit.Translate.Internal.View

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

-- CORE: an aligned exclusive pair stays in one translation quantity.
theorem exclPair_align {va : BitVec 64} (h : IsAligned__1 va 16 = true) :
    va.toNat % 16 = 0 ∧ IsAligned__1 va 8 = true ∧
    IsAligned__1 (Sail.BitVec.addInt va 8) 8 = true := by
  unfold IsAligned__1 at h
  have e : Align_bits va 16 = va := by symm; simpa using h
  have low := alignBits16_toNat va
  rw [e] at low
  have off : va.toNat % 16 = 0 := by omega
  refine ⟨off, isAligned1_of va 8 (by decide) (by omega), ?_⟩
  apply isAligned1_of _ 8 (by decide)
  erw [addInt_natCast va 8, laneQ_toNat va 8 (by omega)]
  omega

theorem exclPair_args {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (ex : acc.exclusive = true) (h : MemReadPremise s va 8 acc) :
    ∃ c, ExclReadArgs s va 8 acc c := by
  rcases h with ⟨_,_,_,_,a,_⟩ | ⟨_,_,_,_,a,_⟩ | ⟨_,_,_,a,_⟩ | ok |
    ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨_,_,_,_,a,_⟩
  all_goals first | exact ok | contradiction | exact (Bool.noConfusion (ex.symm.trans a.plain.1))

theorem exclPair_translate {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    {v : BitVec (8 * 8)} (cfg : cfgAt s va = some c) (gpr : acc.acctype = .AccessType_GPR)
    (aligned : IsAligned__1 va 16 = true)
    (post : ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee 8 v t) :
    cfgAt s (Sail.BitVec.addInt va 8) = some c ∧
      ∃ pa u, okResult (translate c (memOf t) (accessOf acc true) (Sail.BitVec.addInt va 8)) = some (pa,u) := by
  obtain ⟨alt,mem,pa,a,g,p,out,_,hm,_⟩ := post
  have nf : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  have ok : okResult (translate c (memOf s) (accessOf acc true) va) = some (pa,alt.update) := by
    rcases dataTranslation_cases c (memOf s) (accessOf acc true) va nf with
      ⟨b,_,_,_,_,eq,_⟩ | faults
    · rw [eq, List.mem_singleton] at mem
      subst b
      unfold okResult
      rw [eq]
      cases alt
      cases out
      rfl
    · obtain ⟨k,l,h⟩ := faults alt mem
      rw [out] at h
      contradiction
  have off := (exclPair_align aligned).1
  obtain ⟨cfg2,ok2⟩ := translateLaneQ s va c _ cfg pa _ ok 8 (by omega)
  erw [addInt_natCast va 8]
  refine ⟨cfg2, pa + 8, ?_⟩
  unfold memOf
  rw [hm]
  cases upd : alt.update with
  | none => exact ⟨_,ok2⟩
  | some U =>
    rw [memOf_applyUpdate]
    rcases (translate_after_update c (memOf s) _ va _ mem out upd ok2).2 with h | ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩

end
end IsaWitness.Std.Cycle.Proof

