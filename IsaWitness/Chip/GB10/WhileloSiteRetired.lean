/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloSiteDecode
public import IsaWitness.Chip.GB10.SveDecodeOk
public import IsaWitness.Chip.GB10.SveTopOutcome
public import IsaWitness.Chip.GB10.SveSiteReady
public import IsaWitness.Chip.GB10.SveMappedNext
public import IsaWitness.Chip.GB10.SveRetiredUser
import all IsaWitness.Std.Forms.Sve.Whilelo.Fields
public import IsaWitness.Chip.GB10.SveLibcSelect

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Forms.Sve.Whilelo
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

/-- Both WHILELO encodings retire at a mapped PC above the four site offsets. -/
public theorem whilelo_site_retired (w : BitVec 32) (hw : w = 0x25221fe0#32 ∨ w = 0x25221cc1#32) :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ s.regs._PC = 0x0100000000000000#64 ∧
      ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs.PSTATE.EL = EL0 ∧
        final.regs._PC = s.regs._PC + 4#64 ∧
        ∃ drawn sF sX t u, ReachExec s sF sX drawn w ∧
          (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
          PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final := by
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,pc,_,init⟩ :=
    sve_site_ready w (by rcases hw with rfl | rfl <;> decide +kernel)
  obtain ⟨x,word,q,eq,sel⟩ : ∃ x : Fields, encode x = w ∧
      ∃ q : Query, q.word = w ∧ (decoder Empty).select q = some whileloKey := by
    rcases hw with rfl | rfl
    · obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b98) (w := 0x25221fe0#32)
        (k := whileloKey) (by simp)
      exact ⟨⟨0,2,1,31,0⟩,by decide +kernel,q,eq,sel⟩
    · obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b9c) (w := 0x25221cc1#32)
        (k := whileloKey) (by simp)
      exact ⟨⟨0,2,1,6,1⟩,by decide +kernel,q,eq,sel⟩
  subst w
  obtain ⟨t,dec⟩ := whilelo_site_decode x H reach init
  refine ⟨s,c,acc,H,matched,view,pc,?_⟩
  intro real _
  have ok := sve_decode_ok (sve_fetch_frame H reach mem).1 (dec real sX.regs._PC.toNat)
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
  have out := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1
  exact ⟨final,top,sve_retired_user out ok retired done,
    sve_mapped_next H reach matched mem q eq sel (.inr (.inl rfl)) ok retired done,
    drawn,sF,sX,t,u,reach,ok,retired,done⟩

end IsaWitness.Chip.GB10
