/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveInterruptView
import all IsaWitness.Chip.GB10.SveInterruptView
import all IsaWitness.Std.Release.Premises.FetchAccMemory
import all IsaWitness.Std.Release.Premises.FetchAccRegs
import all IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
import all IsaWitness.Std.Arch.Memory.Internal.MpamIFetch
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

open IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
private theorem irq_scope : InScope irqState 0#64 wAcc wCfg ∧ Mem.Store.MemPremises irqState := by
  let w := 0x0420e3e6#32
  have H := hyp w
  have cfg := irq_ready.2.2
  have hc : cfgAt irqState 0#64 = some wCfg := (cfg _).trans (cfg0 w)
  have old := fetch_scope w
  have scopeI : InScope irqState 0#64 wAcc wCfg := by
    refine ⟨hc,old.el0,old.nonsecure,old.kind,old.plain,?_,rfl,rfl,old.aa64el0,old.noA32,
      ?_,old.noSPE,?_,old.descMem⟩
    · decide +kernel
    · rw [accNS]; rfl
    · have present : (runVal (AArch64_GenerateDebugExceptions ()) irqState).isSome = true := by
        decide +kernel
      obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp present
      exact ⟨⟨g,hg,Or.inr mde0⟩,rfl⟩
  have mp : Mem.Store.MemPremises irqState := by
    refine ⟨(premises w).lse2,(premises w).noMTE2,?_⟩
    obtain ⟨_,facts⟩ := Translate.Proof.cfgAt_facts hc
    obtain ⟨_,prior⟩ := Translate.Proof.cfgAt_facts (cfg0 w)
    have h := (premises w).noAlignCheck
    rw [alignmentEnforced_of_regime old.execEL0 old.noA32 prior.v1 prior.regime] at h
    rw [alignmentEnforced_of_regime scopeI.execEL0 scopeI.noA32 facts.v1 facts.regime]
    exact h
  exact ⟨scopeI,mp⟩

public theorem irq_mem : Mem.Store.MemPremises irqState := irq_scope.2

end IsaWitness.Chip.GB10.SveWordExample
