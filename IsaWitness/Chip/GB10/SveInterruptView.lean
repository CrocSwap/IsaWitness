/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveInterruptCheck
import all IsaWitness.Chip.GB10.SveInterruptCheck
import all IsaWitness.Chip.GB10.SveWordReceipt
import IsaWitness.Chip.GB10.SveReachFetch
import IsaWitness.Chip.GB10.SveFetchSuccess
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveWordBytes
import all IsaWitness.Chip.GB10.SveWordTranslation
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Chip.GB10.DcMappedSat
import all IsaWitness.Chip.GB10.SveWordRam
import all IsaWitness.Chip.GB10.SveWordCheck
import all IsaWitness.Chip.GB10.SveWordStart
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Chip.GB10.DcMappedStart
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Chip.GB10.CntbRegistryInv
import IsaWitness.Std.Cycle.Proof.S4Fetch
public import IsaWitness.Chip.GB10.Ld1bBrEntrySat
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryMemory
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Chip.GB10.CntbRegistryMemory
public import IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Model.UserView.LocAlg
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Release.Premises.FetchAccMemory
import all IsaWitness.Chip.GB10.SveFetchTranslation
import all IsaWitness.Chip.GB10.SveFetchStart
import all IsaWitness.Chip.Readiness
public import IsaWitness.Chip.GB10.SveReachObserved
public import IsaWitness.Chip.GB10.SveStageOneOutcome
import all IsaWitness.Chip.GB10.CycleInterruptNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveWordExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Kit.Closure.WKeep (W)


open IsaWitness.Chip

private theorem irq_frame :
    Footprint.Frames [.bOption_InterruptID .__GIC_Pending]
      (Register.__GIC_Pending.set (some (default : InterruptID))) := by
  intro r
  simp only [Footprint.restore,List.foldl,Loc.copy,Register.__GIC_Pending,Regs.ref_Option_InterruptID]
  congr 1
  funext k
  by_cases h : k = .__GIC_Pending <;> simp [h]

private theorem irq_agree {ls : List Loc}
    (d : ∀ k ∈ ls, ∀ l ∈ ([.bOption_InterruptID .__GIC_Pending] : Footprint), LocAlg.overlap k l = false) :
    Agree ls (st 0x0420e3e6#32).regs irqState.regs :=
  fun k hk => LocAlg.agreeAt_symm (LocAlg.frames_unchanged irq_frame (d k hk) _)

private theorem irq_ready :
    UserReadyCycle irqState ∧ MatchesChipFull gb10 irqState.regs ∧
    (∀ va, cfgAt irqState va = cfgAt (st 0x0420e3e6#32) va) := by
  obtain ⟨_,_,_,emu,_,_,_⟩ := CycleL2Sat.Mapped.st_cfg (u := false)
  have prev := ready_for_fetch 0x0420e3e6#32
  refine ⟨CycleL2Cfg.gb10_userReadyCycle irqState ?_
    (kmc_of_agree (irq_agree (by decide +kernel)) prev.cfg.software) emu rfl rfl prev.seeClean,
    (vheWitnessMatches (-1)).full,fun va => ArchFacts.cfgAtControlLocal _ _ va (irq_agree (by decide +kernel))⟩
  obtain ⟨i,a,b,c⟩ := vheWitnessMatches (-1)
  exact ⟨i,a,b,⟨c.paBits,c.pmuCounters,c.debugResources,c.zeroBlock⟩⟩

end IsaWitness.Chip.GB10.SveWordExample

namespace IsaWitness.Chip.GB10.SveWordExample
public theorem irq_view :
    UserReadyCycle irqState ∧ MatchesChipFull gb10 irqState.regs ∧
    fetchWord? irqState irqState.regs._PC = some 0x0420e3e6#32 := by
  refine ⟨irq_ready.1,irq_ready.2.1,?_⟩
  have result0 : okResult (translate wCfg (memOf irqState) fetchAccess 0#64) = some (0x20000, none) := by
    obtain ⟨ats,ng,gp,heq⟩ := fetch_ok 0x0420e3e6#32
    obtain ⟨a, _, _, ha, _, hfa, _, _⟩ := ifetchAcc_run acc_eq
    rw [ha] at hfa
    rw [← hfa]
    change okResult (translate wCfg (memOf (st 0x0420e3e6#32)) (accessOf wAcc true) 0#64) = _
    unfold okResult
    rw [heq]
  refine Eq.trans ?_ (congrArg some (instruction_bytes 0x0420e3e6#32))
  exact fetchWord_readWordLE irqState 0#64 wCfg 0x20000 none
    ((irq_ready.2.2 _).trans (cfg0 _)) (by decide) result0
    (by intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
    (by intro i hi; exact (backed (u := 0x0420e3e6#32) (0x20000 + i) (Or.inr (by omega))).1)

end IsaWitness.Chip.GB10.SveWordExample
