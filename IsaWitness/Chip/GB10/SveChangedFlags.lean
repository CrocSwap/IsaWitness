/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbKeepsFlags
public import IsaWitness.Chip.GB10.Ld1bKeepsFlags
public import IsaWitness.Chip.GB10.St1bKeepsFlags
public import IsaWitness.Chip.GB10.WhileloStageOneCycle
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
open IsaWitness.Std.RegistryV2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Translate
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

public theorem gb10_sve_changed_flags {real : Type} [SailReal real]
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
    (user : final.regs.PSTATE.EL = EL0)
    (changed : ¬ (final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V)) :
    k = whileloKey ∧ ∃ (rn : BitVec 5) (pd : BitVec 4),
      (((s.regs._PC.toNat - base = 0xa1b98 ∨ s.regs._PC.toNat - base = 0xa1c98) ∧
        w = 0x25221fe0#32 ∧ rn = 31 ∧ pd = 0) ∨
      ((s.regs._PC.toNat - base = 0xa1b9c ∨ s.regs._PC.toNat - base = 0xa1c9c) ∧
        w = 0x25221cc1#32 ∧ rn = 6 ∧ pd = 1)) ∧
    let n := (SimdLength.lengthAt s.regs).toNat / 8
    let lhs := operand 64 rn s.regs
    let rhs := operand 64 2 s.regs
    let nz := flags (Sail.BitVec.castWidth (Ones (n := n))) (generate n 1 lhs rhs (0 : BitVec n)) 8
    let ps := (Forms.AddSubImm.setNZCV nz s.regs).PSTATE
    (final.regs.PSTATE.N,final.regs.PSTATE.Z,final.regs.PSTATE.C,final.regs.PSTATE.V) =
      (ps.N,ps.Z,ps.C,ps.V) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩
  · exact (changed (gb10_cntb_keeps_flags (base := base) H matched aligned view (.inl pc) ok user)).elim
  · refine ⟨rfl,31,0,(.inl ⟨.inl pc,rfl,rfl,rfl⟩),?_⟩
    exact (gb10_whilelo_stage_one_cycle (base := base) 31 0 H matched aligned view
      (.inl ⟨.inl pc,rfl,rfl,rfl⟩) ok user).2.2.2.2.2.1
  · refine ⟨rfl,6,1,(.inr ⟨.inl pc,rfl,rfl,rfl⟩),?_⟩
    exact (gb10_whilelo_stage_one_cycle (base := base) 6 1 H matched aligned view
      (.inr ⟨.inl pc,rfl,rfl,rfl⟩) ok user).2.2.2.2.2.1
  · exact (changed (gb10_ld1bBi_keeps_flags (base := base) H matched aligned view
      (by rw [pc]; decide +kernel) ok user)).elim
  · exact (changed (gb10_ld1bBi_keeps_flags (base := base) H matched aligned view
      (by rw [pc]; decide +kernel) ok user)).elim
  · exact (changed (gb10_st1bBi_keeps_flags (base := base) H matched aligned view
      (by rw [pc]; decide +kernel) ok user)).elim
  · exact (changed (gb10_st1bBi_keeps_flags (base := base) H matched aligned view
      (by rw [pc]; decide +kernel) ok user)).elim
  · exact (changed (gb10_cntb_keeps_flags (base := base) H matched aligned view (.inr pc) ok user)).elim
  · refine ⟨rfl,31,0,(.inl ⟨.inr pc,rfl,rfl,rfl⟩),?_⟩
    exact (gb10_whilelo_stage_one_cycle (base := base) 31 0 H matched aligned view
      (.inl ⟨.inr pc,rfl,rfl,rfl⟩) ok user).2.2.2.2.2.1
  · refine ⟨rfl,6,1,(.inr ⟨.inr pc,rfl,rfl,rfl⟩),?_⟩
    exact (gb10_whilelo_stage_one_cycle (base := base) 6 1 H matched aligned view
      (.inr ⟨.inr pc,rfl,rfl,rfl⟩) ok user).2.2.2.2.2.1
  · exact (changed (gb10_ld1bBi_keeps_flags (base := base) H matched aligned view
      (by rw [pc]; decide +kernel) ok user)).elim
  · exact (changed (gb10_ld1bBi_keeps_flags (base := base) H matched aligned view
      (by rw [pc]; decide +kernel) ok user)).elim
  · exact (changed (gb10_st1bBi_keeps_flags (base := base) H matched aligned view
      (by rw [pc]; decide +kernel) ok user)).elim
  · exact (changed (gb10_st1bBi_keeps_flags (base := base) H matched aligned view
      (by rw [pc]; decide +kernel) ok user)).elim

end IsaWitness.Chip.GB10
