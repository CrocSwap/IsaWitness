/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.DupSiteDecode
public import IsaWitness.Chip.GB10.DupStageOnePc
public import IsaWitness.Chip.GB10.SveOtherReady
public import IsaWitness.Chip.GB10.SveRetiredUser
public import IsaWitness.Chip.GB10.SveDecodeOk
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import IsaWitness.Std.Forms.Sve.Dup.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveTopOutcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Chip.GB10.SveStageOneFrame
public import IsaWitness.Chip.GB10.SveReachedPc
public import IsaWitness.Chip.GB10.SveRetiredPc
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip.GB10.SveStageOneRetires
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option maxRecDepth 14000

open IsaWitness.Std.Forms.Sve.Dup

/-- A mapped 64-bit element DUP completes at EL0 and advances the PC by four. -/
theorem dup_site_retired :
    let w := 0x05e03800#32
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ (decoder Empty).select q = some dupKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      s.regs._PC = 0x0100000000000000#64 ∧ sX.mem = s.mem ∧
      s.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 } ∧
      ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
          final.regs.PSTATE.EL = EL0 ∧ final.regs._PC = 0x0100000000000004#64 := by
  intro w
  let row : Pattern model := ⟨dupKey,dup⟩
  have pm : row ∈ patterns := by simp [patterns,row]
  have active : row.active w (-1) := ⟨of_decide_eq_true rfl,by
    change 0x05e03800#32 &&& dup.mask = dup.value
    decide +kernel⟩
  let q : Query := ⟨w,-1,row,pm,active⟩
  have sel : (decoder Empty).select q = some dupKey := pattern_first masks_separated pm active
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,pc,same,init⟩ :=
    sve_other_ready w (by decide +kernel)
  have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
  obtain ⟨x,eq⟩ := encode_onto q.word (sve_selected_word q dup pm sel ready).1.2
  change encode x = w at eq
  obtain ⟨t,dec⟩ := dup_site_decode x H (show ReachExec s sF sX drawn (encode x) by rwa [eq]) init
  rw [eq] at dec
  refine ⟨s,sF,sX,t,c,acc,drawn,q,rfl,sel,H,mem,matched,view,reach,pc,same,init,?_⟩
  intro real _
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  have ok := sve_decode_ok phase (dec real sX.regs._PC.toNat)
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q rfl matched ok
  have out := (gb10_sve_fetch_release (real := real) H reach mem q rfl matched).2.1
  refine ⟨ok,u,final,retired,done,top,sve_retired_user out ok retired done,?_⟩
  have live := out.2.2
  rw [ok,cycleOutcomeReady_ok_iff] at live
  obtain ⟨atPC,branch⟩ := sve_reached_pc H reach
  have frame := gb10_dup_stage_one_pc q sX sel ready phase inv.1.1.2.1.2
    (sve_fetch_match H reach matched) inv t ok
  rw [sve_retired_pc live frame.2.2 (frame.2.1.trans branch) retired done,frame.1,atPC,pc]
  rfl

end IsaWitness.Chip.GB10
end
