/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbStageOneCycle
public import IsaWitness.Chip.GB10.WhileloStageOneCycle
public import IsaWitness.Chip.GB10.Ld1bBiStageOneCycle
public import IsaWitness.Chip.GB10.St1bBiStageOneCycle
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

/-- For a stage-one cycle returning to EL0, only WHILELO can change
a predicate register and only LD1B can change a vector register. -/
theorem gb10_sve_stage_one_banks {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (h : (s.regs._PC.toNat - base,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    (k ≠ whileloKey → final.regs._P = s.regs._P) ∧
    (k ≠ ld1bBiKey → final.regs._Z = s.regs._Z) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with
    ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ |
    ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩
  · obtain ⟨_,_,p,z,_⟩ := gb10_cntb_stage_one_cycle (base := base) H matched aligned view (.inl pc) ok user
    exact ⟨fun _ => p,fun _ => z⟩
  · obtain ⟨_,_,z,_⟩ := gb10_whilelo_stage_one_cycle (base := base) 31 0 H matched aligned view
      (.inl ⟨.inl pc,rfl,rfl,rfl⟩) ok user
    exact ⟨fun ne => False.elim (ne rfl),fun _ => z⟩
  · obtain ⟨_,_,z,_⟩ := gb10_whilelo_stage_one_cycle (base := base) 6 1 H matched aligned view
      (.inr ⟨.inl pc,rfl,rfl,rfl⟩) ok user
    exact ⟨fun ne => False.elim (ne rfl),fun _ => z⟩
  · have p := (gb10_ld1bBi_stage_one_cycle (base := base) H matched aligned view (by rw [pc]; simp) ok user).2
    exact ⟨fun _ => p,fun ne => False.elim (ne rfl)⟩
  · have p := (gb10_ld1bBi_stage_one_cycle (base := base) H matched aligned view (by rw [pc]; simp) ok user).2
    exact ⟨fun _ => p,fun ne => False.elim (ne rfl)⟩
  · obtain ⟨_,p,z,_⟩ := gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view (by rw [pc]; simp) ok user
    exact ⟨fun _ => p,fun _ => z⟩
  · obtain ⟨_,p,z,_⟩ := gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view (by rw [pc]; simp) ok user
    exact ⟨fun _ => p,fun _ => z⟩
  · obtain ⟨_,_,p,z,_⟩ := gb10_cntb_stage_one_cycle (base := base) H matched aligned view (.inr pc) ok user
    exact ⟨fun _ => p,fun _ => z⟩
  · obtain ⟨_,_,z,_⟩ := gb10_whilelo_stage_one_cycle (base := base) 31 0 H matched aligned view
      (.inl ⟨.inr pc,rfl,rfl,rfl⟩) ok user
    exact ⟨fun ne => False.elim (ne rfl),fun _ => z⟩
  · obtain ⟨_,_,z,_⟩ := gb10_whilelo_stage_one_cycle (base := base) 6 1 H matched aligned view
      (.inr ⟨.inr pc,rfl,rfl,rfl⟩) ok user
    exact ⟨fun ne => False.elim (ne rfl),fun _ => z⟩
  · have p := (gb10_ld1bBi_stage_one_cycle (base := base) H matched aligned view (by rw [pc]; simp) ok user).2
    exact ⟨fun _ => p,fun ne => False.elim (ne rfl)⟩
  · have p := (gb10_ld1bBi_stage_one_cycle (base := base) H matched aligned view (by rw [pc]; simp) ok user).2
    exact ⟨fun _ => p,fun ne => False.elim (ne rfl)⟩
  · obtain ⟨_,p,z,_⟩ := gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view (by rw [pc]; simp) ok user
    exact ⟨fun _ => p,fun _ => z⟩
  · obtain ⟨_,p,z,_⟩ := gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view (by rw [pc]; simp) ok user
    exact ⟨fun _ => p,fun _ => z⟩

end IsaWitness.Chip.GB10
end
