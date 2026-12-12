/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneGpr
public import IsaWitness.Chip.GB10.SveStageOneBanks
public import IsaWitness.Chip.GB10.WhileloOtherP
public import IsaWitness.Chip.GB10.Ld1bBiOtherZ
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- Each changed register identifies the instruction family and destination
on a user return from any of the fourteen sites. -/
theorem gb10_sve_stage_one_writes {real : Type} [SailReal real]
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
    (∀ i : Fin 31, final.regs.gpr[i.val] ≠ s.regs.gpr[i.val] → k = cntbKey ∧ i.val = 6) ∧
    (∀ i : Fin 16, final.regs._P[i] ≠ s.regs._P[i] →
      k = whileloKey ∧ i.val = (w.extractLsb' 0 4).toNat) ∧
    (∀ i : Fin 32, final.regs._Z[i] ≠ s.regs._Z[i] →
      k = ld1bBiKey ∧ i.val = (w.extractLsb' 0 5).toNat) := by
  obtain ⟨other,gpr⟩ := gb10_sve_stage_one_gpr H matched aligned view h ok user
  obtain ⟨pred,vec⟩ := gb10_sve_stage_one_banks H matched aligned view h ok user
  refine ⟨?_,?_,?_⟩
  · intro i changed
    constructor
    · apply Classical.byContradiction; intro ne
      exact changed (by rw [gpr ne])
    · apply Classical.byContradiction; intro ne
      exact changed (other i ne)
  · intro i changed
    have key : k = whileloKey := by
      apply Classical.byContradiction; intro ne
      exact changed (by rw [pred ne])
    refine ⟨key,?_⟩
    apply Classical.byContradiction; intro ne
    apply changed
    refine gb10_whilelo_other_p (base := base) H matched aligned view ?_ ok user i ne
    subst k
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with
      ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ |
      ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩
    all_goals first | exact absurd hk (by decide) | rw [pc]; simp
  · intro i changed
    have key : k = ld1bBiKey := by
      apply Classical.byContradiction; intro ne
      exact changed (by rw [vec ne])
    refine ⟨key,?_⟩
    apply Classical.byContradiction; intro ne
    apply changed
    refine gb10_ld1bBi_other_z (base := base) H matched aligned view ?_ ok user i ne
    subst k
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with
      ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ |
      ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩ | ⟨pc,rfl,hk⟩
    all_goals first | exact absurd hk (by decide) | rw [pc]; simp

end IsaWitness.Chip.GB10
end
