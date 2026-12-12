/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneSat
public import IsaWitness.Chip.GB10.SveReachObserved

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false

/-- Each site supplies the exact word and key. The witness uses its own
mapped PC, independently of the inventory site. -/
public theorem sve_observed_sat {pc : Nat} {w : BitVec 32} {k : Key model}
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
    ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ q.floor = -1 ∧ (decoder Empty).select q = some k ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      cycleA64Word s = some w ∧ fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
      ∀ (real : Type) [SailReal real],
        NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s ∧
        KeepsBtt (__TopLevel (real := real) ()) s := by
  obtain ⟨q,eq,floor,sel,_⟩ := SveLibc.selected_at h
  have hw : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> decide +kernel
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,result,safe⟩ := sve_stage_one_sat w k q eq sel hw
  exact ⟨s,sF,sX,c,acc,drawn,q,eq,floor,sel,H,mem,matched,sve_reach_observed H reach,
    view,reach,result,safe⟩

end IsaWitness.Chip.GB10
