/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneSat
public import IsaWitness.Chip.GB10.SveReachObserved

public import IsaWitness.Chip.GB10.SveSiteFetch
public import IsaWitness.Chip.GB10.SveObservedOutcome
import all IsaWitness.Chip.GB10.SveSiteFetch
import all IsaWitness.Chip.GB10.SveSiteImage
import all IsaWitness.Chip.GB10.SveSiteQuiet
import all IsaWitness.Chip.GB10.CycleEventsSat
import IsaWitness.Chip.GB10.SveReachFetch
import IsaWitness.Chip.GB10.SveFetchSuccess
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace SveSiteExample
private theorem no_pending (u : BitVec 32) (h : CycleEventsSat.pendCheck (image u) = true) :
    ∃ req s0 s1, UserView.cycleDraws (image u) = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1 := by
  unfold CycleEventsSat.pendCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h

private theorem sve_word_valid (w : BitVec 32)
    (hw : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401]) :
    valid w = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact quiet0
  · exact quiet1
  · exact quiet2
  · exact quiet3
  · exact quiet4
  · exact quiet5
  · exact quiet6

private theorem receipt (u : BitVec 32) (quiet : CycleEventsSat.pendCheck (image u) = true) :
    ∃ sF sX drawn, ReachExec (image u) sF sX drawn (u) := by
  have H := hyp u
  obtain ⟨req,s0,s1,hd,hp⟩ := no_pending u quiet
  obtain ⟨s4,drawn,rf⟩ := sve_reach_fetch H hd hp
  obtain ⟨sF,sX,reach⟩ := sve_fetch_success H rf (by rw [aligned]; rfl) (fetch_view u)
  exact ⟨sF,sX,drawn,reach⟩

end SveSiteExample

/-- Every roster tuple has a mapped, observed top-level run with its
actual offset. The relocation base is chosen separately for each site. -/
public theorem sve_site_sat {pc : Nat} {w : BitVec 32} {k : Key model}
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
      cycleA64Word s = some w ∧ fetchWord? s s.regs._PC = some w ∧
      ∀ (real : Type) [SailReal real], ∃ drawn sF sX final,
        ReachExec s sF sX drawn w ∧
        (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        SveRetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn sX final := by
  have bounds : pc ≤ 0x0100000000000000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> decide
  have hw : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> decide +kernel
  obtain ⟨sF,sX,drawn,reach⟩ := SveSiteExample.receipt w (SveSiteExample.sve_word_valid w hw)
  have H := SveSiteExample.hyp w
  have mt : MatchesChipFull gb10 (SveSiteExample.image w).regs := (vheWitnessMatches (-1)).full
  have obs := sve_reach_observed H reach
  let base := 0x0100000000000000 - pc
  have eq : (SveSiteExample.image w).regs._PC.toNat = base + pc := Nat.sub_add_cancel bounds |>.symm
  refine ⟨base,_,_,_,eq,(by rw [SveSiteExample.aligned]; decide +kernel),H,mt,obs,SveSiteExample.fetch_view w,?_⟩
  intro real _
  have offset : (SveSiteExample.image w).regs._PC.toNat - base = pc := by omega
  rw [← offset] at h
  exact (gb10_sve_observed_outcome (real := real) H mt obs h).2.2.2.1

end IsaWitness.Chip.GB10
