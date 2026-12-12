/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveInterruptAccess
import all IsaWitness.Chip.GB10.SveInterruptRam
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
private theorem irq_hyp : SveFetchHyp irqState wCfg wAcc := by
  let w := 0x0420e3e6#32
  have H := hyp w
  have acc := irq_access.trans (access 0x0420e3e6#32)
  refine ⟨irq_view.1,acc,?_,H.noResidual,rfl,H.hnoReset,rfl,H.syncCfg,H.nonSecure,irq_ram⟩
  · refine .mapped irq_scope.1 irq_mem ?_
    intro alt halt
    obtain ⟨ats,ng,gp,heq⟩ := fetch_ok w
    change alt ∈ (translate wCfg (memOf (st w)) (accessOf wAcc true) 0#64).alts at halt
    rw [heq,List.mem_singleton] at halt
    subst alt
    refine ⟨0x20000,ats,ng,gp,rfl,?_,by decide,?_⟩
    · intro i hi
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide
    · intro i hi
      exact (backed (u := w) (0x20000 + i) (Or.inr (by omega))).1
public theorem irq_fetch : ∃ c acc, SveFetchHyp irqState c acc := ⟨_,_,irq_hyp⟩

end IsaWitness.Chip.GB10.SveWordExample
