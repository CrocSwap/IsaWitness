/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneRelease
public import IsaWitness.Chip.GB10.SveStageOneFrame
public import IsaWitness.Chip.GB10.CntbSiteRetired
public import IsaWitness.Chip.GB10.WhileloSiteRetired
public import IsaWitness.Chip.GB10.Ld1bBiSiteRetired
public import IsaWitness.Chip.GB10.St1bBiSiteRetired
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem retiring_word (w : BitVec 32)
    (hw : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401]) :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ fetchWord? s s.regs._PC = some w ∧
      s.regs._PC = 0x0100000000000000#64 ∧ ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs.PSTATE.EL = EL0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨s,_,_,_,c,acc,_,_,_,_,H,_,mt,view,_,pc,_,_,_,ret⟩ := cntb_site_retired
    refine ⟨s,c,acc,H,mt,view,pc,?_⟩
    intro real _
    obtain ⟨_,_,final,_,_,ok,user,_⟩ := ret real
    exact ⟨final,ok,user⟩
  · obtain ⟨s,c,acc,H,mt,view,pc,ret⟩ := whilelo_site_retired 0x25221fe0 (by decide)
    refine ⟨s,c,acc,H,mt,view,pc,?_⟩
    intro real _
    obtain ⟨final,ok,user,_⟩ := ret real
    exact ⟨final,ok,user⟩
  · obtain ⟨s,c,acc,H,mt,view,pc,ret⟩ := whilelo_site_retired 0x25221cc1 (by decide)
    refine ⟨s,c,acc,H,mt,view,pc,?_⟩
    intro real _
    obtain ⟨final,ok,user,_⟩ := ret real
    exact ⟨final,ok,user⟩
  · exact ld1bBi_site_retired 0xa400a020 (by decide)
  · exact ld1bBi_site_retired 0xa401a421 (by decide)
  · exact st1bBi_site_retired 0xe400e000 (by decide)
  · exact st1bBi_site_retired 0xe401e401 (by decide)

/-- Each tuple admits a relocation and mapped initial state where the
instruction retires, returns at EL0 and advances exactly four bytes.
The base and image are existential for each tuple individually. -/
public theorem sve_site_retired {pc : Nat} {w : BitVec 32} {k : Key model}
    (h : (pc,w,k) ∈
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
       (0xa1cac,0xe401e401#32,st1bBiKey)]) :
    ∃ (base : Nat) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      s.regs._PC.toNat = base + pc ∧ s.regs._PC.toNat % 4 = 0 ∧
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧
      ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        final.regs.PSTATE.EL = EL0 ∧ final.regs._PC = s.regs._PC + 4#64 ∧
        cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
          (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
          ∃ t u, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
            PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final := by
  have bounds : pc ≤ 0x0100000000000000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> decide
  have hw : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> decide +kernel
  obtain ⟨s,c,acc,H,matched,view,start,retire⟩ := retiring_word w hw
  let base := 0x0100000000000000 - pc
  have eq : s.regs._PC.toNat = base + pc := by rw [start]; exact (Nat.sub_add_cancel bounds).symm
  have aligned : s.regs._PC.toNat % 4 = 0 := by rw [start]; decide
  refine ⟨base,s,c,acc,eq,aligned,H,matched,view,?_⟩
  intro real _
  obtain ⟨final,ok,user⟩ := retire real
  have offset : s.regs._PC.toNat - base = pc := by omega
  rw [← offset] at h
  exact ⟨final,ok,user,gb10_sve_stage_one_next H matched aligned view h ok user,
    (gb10_sve_stage_one_iff H matched aligned view h ok).1.mp user⟩

end IsaWitness.Chip.GB10
