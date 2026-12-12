/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbSiteRetired
import IsaWitness.Chip.GB10.CntbStageOneCycle
import IsaWitness.Chip.GB10.CntbKeepsFlags
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Forms.Sve.PredicateCount.Defs

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Cntb
set_option autoImplicit false

public theorem cntb_site_effect :
    let w := 0x0420e3e6#32
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ fetchWord? s s.regs._PC = some w ∧
      s.regs._PC = 0x0100000000000000#64 ∧
      s.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 } ∧
      ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        final.regs.PSTATE.EL = EL0 ∧ final.regs._PC = 0x0100000000000004#64 ∧
        final.regs.gpr[6] = 16#64 ∧ final.regs.gpr = s.regs.gpr.setIfInBounds 6 16#64 ∧
        final.regs._P = s.regs._P ∧ final.regs._Z = s.regs._Z ∧ final.mem = s.mem ∧
        final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V := by
  intro w
  obtain ⟨s,sF,sX,t,c,acc,drawn,q,_,_,H,_,matched,view,reach,pc,same,init,_,receipt⟩ := cntb_site_retired
  refine ⟨s,c,acc,H,matched,view,pc,init,?_⟩
  intro real _
  obtain ⟨_,u,final,_,_,ok,user,x6,next⟩ := receipt real
  have aligned : s.regs._PC.toNat % 4 = 0 := by rw [pc]; decide +kernel
  have site : s.regs._PC.toNat - (0x0100000000000000 - 0xa1b8c) = 0xa1b8c := by rw [pc]; decide +kernel
  have flags := gb10_cntb_keeps_flags H matched aligned view (.inl site) ok user
  obtain ⟨_,g,p,z,pa,up,tr,post⟩ := gb10_cntb_stage_one_cycle H matched aligned view (.inl site) ok user
  obtain ⟨⟨_,_,tr',fetch⟩,_⟩ := sve_stage_one_entry H reach aligned view
  rw [tr] at tr'
  cases tr'
  have vl := (sve_site_gates H reach init).2.2.2.2.2.2.2.2.2.2.2.2
  rw [SveFetchExample.length_frame H reach] at vl
  have count : countValue 0#4 31#5 s.regs = 16#64 := by unfold countValue; rw [vl]; rfl
  rw [count] at g
  exact ⟨final,ok,user,next,x6,g,p,z,post.trans (fetch.symm.trans same),flags⟩

end IsaWitness.Chip.GB10
