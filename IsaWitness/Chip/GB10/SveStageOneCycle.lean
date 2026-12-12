/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveReachObserved
public import IsaWitness.Chip.GB10.SveStageOneOutcome
import all IsaWitness.Chip.GB10.CycleInterruptNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

theorem gb10_sve_poll {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs) :
    ∃ req t, cycleDraws s = .ok req s ∧
      (TakePendingInterrupts req s = .ok false t ∨
       TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) := by
  obtain ⟨req,s0,draw⟩ := cycleDraws_ok s H.ready.cfg.debugOff
  rw [cycleDraws_state draw] at draw
  have phase := (cycleExecReady_iff s).2 ⟨userReadyCycle_to_stepReady H.ready H.hnoReset,H.nonSecure⟩
  have cfg : CycleInterruptEntryConfig s.regs :=
    ⟨H.syncCfg.1,featureAt_of_commonFeature (matchesChip_of_full matched) (by decide),
      H.syncCfg.2.1,featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)⟩
  obtain ⟨t,poll⟩ := cyclePendingInterrupt_outcome s req phase cfg
  exact ⟨req,t,draw,poll⟩

/-- An interrupt may preempt the mapped instruction. Otherwise the source
observer sees the site word and the cycle ends by retirement or exception. -/
theorem gb10_sve_stage_one_cycle {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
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
       (0xa1cac,0xe401e401#32,st1bBiKey)]) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      ((∃ req, cycleDraws s = .ok req s ∧
          TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) final) ∨
       (cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
         (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
         SveRetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn sX final)) := by
  obtain ⟨req,t,draw,poll | taken⟩ := gb10_sve_poll H matched
  · have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
    obtain ⟨⟨drawn,sF,sX,final,reach,result,ok,outcome⟩,_⟩ :=
      gb10_sve_stage_one_outcome (real := real) H draw poll aligned view mem matched h
    exact ⟨final,ok,.inr ⟨sve_reach_observed H reach,drawn,sF,sX,reach,result,outcome⟩⟩
  · exact ⟨t,topLevel_eq_interruptEntry H.ready.cfg.debugOff draw taken,.inl ⟨req,draw,taken⟩⟩

end IsaWitness.Chip.GB10
end
