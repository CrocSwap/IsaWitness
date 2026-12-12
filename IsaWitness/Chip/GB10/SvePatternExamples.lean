/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternControl
public import IsaWitness.Chip.GB10.SveOtherPoll
import all IsaWitness.Chip.GB10.SveSiteRetired
import all IsaWitness.Chip.GB10.SveSitePreempted
import all IsaWitness.Chip.GB10.SveSitePending
import all IsaWitness.Chip.GB10.SveSiteImage
import IsaWitness.Chip.GB10.DupSiteRetired
import IsaWitness.Chip.GB10.PtrueSiteRetired
import IsaWitness.Chip.GB10.Ld1bBrSiteRetired
import IsaWitness.Chip.GB10.St1bBrSiteRetired
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView
open IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem representative (p : Pattern model) (hp : p ∈ patterns) :
    ∃ w : BitVec 32, w &&& p.descriptor.mask = p.descriptor.value ∧
      (w ∈ [0x0420e3e6,0x25221fe0,0xa400a020,0xe400e000] ∨
       w ∈ [0x05e03800,0x25d8e3e0,0xa4004000,0xe4004000]) := by
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0x25221fe0,by decide +kernel,by decide +kernel⟩
  · exact ⟨0x0420e3e6,by decide +kernel,by decide +kernel⟩
  · exact ⟨0x05e03800,by decide +kernel,by decide +kernel⟩
  · exact ⟨0x25d8e3e0,by decide +kernel,by decide +kernel⟩
  · exact ⟨0xa4004000,by decide +kernel,by decide +kernel⟩
  · exact ⟨0xa400a020,by decide +kernel,by decide +kernel⟩
  · exact ⟨0xe4004000,by decide +kernel,by decide +kernel⟩
  · exact ⟨0xe400e000,by decide +kernel,by decide +kernel⟩

private theorem other_retired (w : BitVec 32)
    (hw : w ∈ [0x05e03800,0x25d8e3e0,0xa4004000,0xe4004000]) :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ fetchWord? s s.regs._PC = some w ∧
      s.regs._PC = 0x0100000000000000#64 ∧ ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs.PSTATE.EL = EL0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · obtain ⟨s,_,_,_,c,acc,_,_,_,_,H,_,mt,view,_,pc,_,_,ret⟩ := dup_site_retired
    refine ⟨s,c,acc,H,mt,view,pc,?_⟩
    intro real _
    obtain ⟨_,_,final,_,_,ok,user,_⟩ := ret real
    exact ⟨final,ok,user⟩
  · obtain ⟨s,_,_,_,c,acc,_,_,_,_,H,_,mt,view,_,pc,_,_,_,ret⟩ := ptrue_site_retired
    refine ⟨s,c,acc,H,mt,view,pc,?_⟩
    intro real _
    obtain ⟨_,_,final,_,_,ok,user,_⟩ := ret real
    exact ⟨final,ok,user⟩
  · obtain ⟨s,_,_,_,c,acc,_,_,_,_,H,_,mt,view,_,pc,_,ret⟩ := ld1bBr_site_retired
    refine ⟨s,c,acc,H,mt,view,pc,?_⟩
    intro real _
    obtain ⟨_,_,final,_,_,ok,user,_⟩ := ret real
    exact ⟨final,ok,user⟩
  · obtain ⟨s,_,_,_,c,acc,_,_,_,_,H,_,mt,view,_,pc,_,ret⟩ := st1bBr_site_retired
    refine ⟨s,c,acc,H,mt,view,pc,?_⟩
    intro real _
    obtain ⟨_,_,final,_,_,ok,user,_⟩ := ret real
    exact ⟨final,ok,user⟩

/-- For each supported pattern one matching instruction word admits both
outcomes at the same nonzero PC, on separately initialized states. -/
theorem gb10_sve_pattern_examples (p : Pattern model) (hp : p ∈ patterns) :
    ∃ (w : BitVec 32) (s t : State) (c d : Translate.Cfg) (acc irq : AccessDescriptor),
      w &&& p.descriptor.mask = p.descriptor.value ∧
      s.regs._PC = 0x0100000000000000#64 ∧ t.regs._PC = s.regs._PC ∧
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ fetchWord? s s.regs._PC = some w ∧
      SveFetchHyp t d irq ∧ MatchesChipFull gb10 t.regs ∧ fetchWord? t t.regs._PC = some w ∧
      ∀ (real : Type) [SailReal real], ∃ retired taken,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () retired ∧
        cycleA64Word s = some w ∧ retired.regs.PSTATE.EL = EL0 ∧
        retired.regs._PC = s.regs._PC + 4#64 ∧
        (__TopLevel (real := real) () : SailM Unit) t = .ok () taken ∧
        cycleA64Word t = none ∧ taken.regs.PSTATE.EL ≠ EL0 ∧
        taken.regs.bank_BitVec_64 (Exception.elrOf taken.regs.PSTATE.EL) = s.regs._PC ∧
        taken.regs.gpr = t.regs.gpr := by
  obtain ⟨w,hit,words⟩ := representative p hp
  have old (h : w ∈ [0x0420e3e6,0x25221fe0,0xa400a020,0xe400e000]) :
      w ∈ [0x0420e3e6,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨s,c,acc,H,mt,view,pc,ret⟩ :=
    words.elim (fun h => retiring_word w (old h)) (other_retired w)
  have irqPath : ∃ (t : State) (d : Translate.Cfg) (irq : AccessDescriptor),
      t.regs._PC = s.regs._PC ∧ SveFetchHyp t d irq ∧ MatchesChipFull gb10 t.regs ∧
      fetchWord? t t.regs._PC = some w ∧ cycleA64Word t = none := by
    rcases words with h | h
    · have T := SveSiteExample.pending_hyp w
      obtain ⟨_,matchT,fetchT⟩ := SveSiteExample.irq_view w
      obtain ⟨req,z,draw,skip | taken⟩ := gb10_sve_poll T matchT
      · exact (SveSiteExample.irq_poll_not_false w (old h) draw skip).elim
      exact ⟨_,_,_,pc.symm,T,matchT,fetchT,sve_taken_no_word T draw taken⟩
    obtain ⟨_,t,_,d,_,irq,_,addr,_,_,_,_,_,T,matchT,fetchT,none,_⟩ := sve_other_poll w h
    exact ⟨t,d,irq,addr.trans pc.symm,T,matchT,fetchT,none⟩
  obtain ⟨t,d,irq,addr,T,matchT,fetchT,none⟩ := irqPath
  refine ⟨w,s,t,c,d,acc,irq,hit,pc,addr,H,mt,view,T,matchT,fetchT,?_⟩
  intro real _
  have aligned : s.regs._PC.toNat % 4 = 0 := by rw [pc]; decide +kernel
  have alignedT : t.regs._PC.toNat % 4 = 0 := by rw [addr]; exact aligned
  obtain ⟨r,ok,user⟩ := ret real
  obtain ⟨z,topT,_,out⟩ := gb10_sve_pattern_control (real := real) T matchT alignedT fetchT p hp hit
  rcases out with ⟨_,obs,_⟩ | ⟨above,gpr,saved,_⟩
  · rw [none] at obs
    cases obs
  exact ⟨r,z,ok,(gb10_sve_word_retires H mt aligned view p hp hit ok user).1,user,
    gb10_sve_pattern_next H mt aligned view p hp hit ok user,topT,none,above,saved.trans addr,gpr⟩

end IsaWitness.Chip.GB10
end
