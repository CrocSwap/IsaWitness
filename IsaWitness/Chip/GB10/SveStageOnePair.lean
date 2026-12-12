/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveWordQuiet
import all IsaWitness.Chip.GB10.SveWordStart
import all IsaWitness.Chip.GB10.SveWordReceipt
import all IsaWitness.Chip.GB10.SveWordTranslation
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CycleEventsSat
public import IsaWitness.Chip.GB10.CntbStageOneFinal
public import IsaWitness.Chip.GB10.SveInterruptCheck
public import IsaWitness.Chip.GB10.SveInterruptView
public import IsaWitness.Chip.GB10.SveInterruptHyp
import all IsaWitness.Chip.GB10.SveInterruptHyp
public import IsaWitness.Chip.GB10.SveObservedNone
import all IsaWitness.Chip.GB10.SveInterruptCheck
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.OutcomeDefs
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open SveWordExample
open S3StoreOkSat.MappedRW (wCfg wAcc)


open Sail.ConcurrencyInterfaceV1 IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.UserView.Decode

/-- On the same mapped CNTB image, changing only the pending interrupt
separates retirement with X6 = 16 from preemption before word observation. -/
public theorem sve_stage_one_pair {real : Type} [SailReal real] :
    let w := 0x0420e3e6#32
    ∃ (s i : State) (c : Translate.Cfg) (acc : AccessDescriptor) (final entered : State),
      i = {s with regs := Register.__GIC_Pending.set (some (default : InterruptID)) s.regs} ∧
      Register.__GIC_Pending.get i.regs ≠ Register.__GIC_Pending.get s.regs ∧
      i.mem = s.mem ∧ i.regs._PC = s.regs._PC ∧ s.regs._PC = 0#64 ∧
      (∀ j : Nat, j < 4 → BackedRam s (0x20000 + j) ∧ BackedRam i (0x20000 + j)) ∧
      SveFetchHyp s c acc ∧ SveFetchHyp i c acc ∧
      MatchesChipFull gb10 s.regs ∧ MatchesChipFull gb10 i.regs ∧
      fetchWord? s s.regs._PC = some w ∧ fetchWord? i i.regs._PC = some w ∧
      cycleA64Word s = some w ∧ cycleA64Word i = none ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs.gpr[6] = 16#64 ∧
      (__TopLevel (real := real) () : SailM Unit) i = .ok () entered ∧
      (∃ req, cycleDraws i = .ok req i ∧ TakePendingInterrupts req i =
        .error (.User (.Error_ExceptionTaken ())) entered) ∧
      ∃ sF sX drawn t u, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final := by
  intro w
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b8c) (w := w) (k := cntbKey) (by simp [w])
  obtain ⟨sF,sX,drawn,reach⟩ := receipt w quiet0
  have H := hyp w
  have matched : MatchesChipFull gb10 (st w).regs := (vheWitnessMatches (-1)).full
  obtain ⟨t,x6,dec⟩ := cntb_stage_one_decode H reach rfl
  have ok := sve_decode_ok (sve_fetch_frame H reach (premises w)).1 (dec real sX.regs._PC.toNat)
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach (premises w) q eq matched ok
  have ready := (gb10_sve_fetch_release (real := real) H reach (premises w) q eq matched).2.1.2.2
  rw [ok,cycleOutcomeReady_ok_iff] at ready
  obtain ⟨_,mi,view⟩ := irq_view
  obtain ⟨req,entered,draw,skip | taken⟩ := gb10_sve_poll irq_hyp mi
  · exact (irq_poll_not_false draw skip).elim
  refine ⟨st w,irqState,wCfg,wAcc,final,entered,rfl,?_,rfl,rfl,rfl,?_,H,irq_hyp,matched,mi,
    fetch_view w,view,sve_reach_observed H reach,sve_taken_no_word irq_hyp draw taken,
    top,?_,topLevel_eq_interruptEntry irq_hyp.ready.cfg.debugOff draw taken,
    ⟨req,draw,taken⟩,sF,sX,drawn,t,u,reach,ok,retired,done⟩
  · intro h
    cases h
  · intro j hj
    have hb := backed (u := w) (0x20000 + j) (Or.inr (by omega))
    exact ⟨hb,hb⟩
  · rw [(sve_retired_regs ready retired done).1]
    exact x6

end IsaWitness.Chip.GB10
