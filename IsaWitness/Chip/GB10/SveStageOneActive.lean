/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneIdle
public import IsaWitness.Chip.GB10.SveStageOneReadOnly
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

/-- A memory change beyond the descriptor update requires an active byte
load or store. The predicate is read from the initial register bank. -/
theorem gb10_sve_stage_one_active {real : Type} [SailReal real]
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
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      (final.mem ≠ applyUpdate c.ee s.mem u →
        (k = ld1bBiKey ∨ k = st1bBiKey) ∧
        Forms.Sve.Bytes.pValue ⟨(w.extractLsb' 10 3).toNat, by
        have := (w.extractLsb' 10 3).isLt; omega⟩
      (Ld1bRegistry.predicateSize (SimdLength.lengthAt s.regs).toNat) s.regs ≠ 0) := by
  obtain ⟨_,_,_,_,reach,_⟩ := gb10_sve_stage_one_frame H matched aligned view h ok user
  obtain ⟨pa,u,tr,_⟩ := (sve_stage_one_entry H reach aligned view).1
  refine ⟨pa,u,tr,?_⟩
  intro changed
  have exclude : ¬ (∃ p v, okResult (translate c (memOf s) fetchAccess s.regs._PC) =
      some (p,v) ∧ final.mem = applyUpdate c.ee s.mem v) := by
    rintro ⟨p,v,eq,mem⟩
    rw [tr] at eq
    cases eq
    exact changed mem
  have casesAt : ((s.regs._PC.toNat - base,w) ∈
      [(0xa1b8c,0x0420e3e6#32),(0xa1b98,0x25221fe0#32),(0xa1b9c,0x25221cc1#32),
       (0xa1c8c,0x0420e3e6#32),(0xa1c98,0x25221fe0#32),(0xa1c9c,0x25221cc1#32)]) ∨
      ((k = ld1bBiKey ∨ k = st1bBiKey) ∧ (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ba8,0xe400e000#32),(0xa1bac,0xe401e401#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32),
       (0xa1ca8,0xe400e000#32),(0xa1cac,0xe401e401#32)]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩
    · left; rw [pc]; simp
    · left; rw [pc]; simp
    · left; rw [pc]; simp
    · right; refine ⟨.inl rfl,?_⟩; rw [pc]; simp
    · right; refine ⟨.inl rfl,?_⟩; rw [pc]; simp
    · right; refine ⟨.inr rfl,?_⟩; rw [pc]; simp
    · right; refine ⟨.inr rfl,?_⟩; rw [pc]; simp
    · left; rw [pc]; simp
    · left; rw [pc]; simp
    · left; rw [pc]; simp
    · right; refine ⟨.inl rfl,?_⟩; rw [pc]; simp
    · right; refine ⟨.inl rfl,?_⟩; rw [pc]; simp
    · right; refine ⟨.inr rfl,?_⟩; rw [pc]; simp
    · right; refine ⟨.inr rfl,?_⟩; rw [pc]; simp
  rcases casesAt with reg | ⟨key,site⟩
  · exact (exclude (gb10_sve_stage_one_read_only H matched aligned view reg ok user)).elim
  exact ⟨key,fun mask => exclude (gb10_sve_stage_one_idle H matched aligned view site mask ok user)⟩

end IsaWitness.Chip.GB10
end
