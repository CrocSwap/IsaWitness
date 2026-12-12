/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveInterruptScope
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
public theorem irq_ram : Cycle.DataMemoryBacked irqState := by
  have H := hyp 0x0420e3e6#32
  have cfg := irq_ready.2.2
  have scopeI := irq_scope.1
  have hb := H.hdataBacked
  refine ⟨fun va => (cfg va).symm ▸ hb.cfg va,?_,?_,?_,?_⟩
  · intro va c hc
    exact hb.walkBacked va c ((cfg va).symm.trans hc)
  · intro va c hc
    exact hb.pageBacked va c ((cfg va).symm.trans hc)
  · intro va c hc a hf hw alt ha pa attrs ng gp ho va2 c2 hc2
    exact hb.tablesProtected va c ((cfg va).symm.trans hc) a hf hw alt ha pa attrs ng gp ho
      va2 c2 ((cfg va2).symm.trans hc2)
  · intro k
    have h := bigEndian_run_noNV2 k irqState rfl rfl scopeI.aa64el0 scopeI.noA32 H.syncCfg.2.2
    unfold Translate.runVal
    rw [h]
    change some (LdstKit.BigEnd.bigEnd0 irqState.regs) = some false
    exact congrArg some (by decide +kernel : LdstKit.BigEnd.bigEnd0 CntbRegistry.start.regs = false)

end IsaWitness.Chip.GB10.SveWordExample
