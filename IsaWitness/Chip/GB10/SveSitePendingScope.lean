/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveSiteScope
import all IsaWitness.Chip.GB10.SveSitePendingView
import all IsaWitness.Chip.GB10.SveSitePending
import all IsaWitness.Chip.GB10.SveInterruptAccess
import all IsaWitness.Chip.GB10.SveSiteImage
import all IsaWitness.Chip.GB10.SveSitePremises
import all IsaWitness.Chip.GB10.SveSiteCheck
import all IsaWitness.Chip.GB10.SveSiteControls
import IsaWitness.Std.Release.Premises.FetchAccMemory
import all IsaWitness.Chip.GB10.SveFetchTranslation
import all IsaWitness.Std.Release.Premises.AsyncRun
import all IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveWordImage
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

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveSiteExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime IsaWitness.Std.Mem IsaWitness.Std.SimdAccess

private theorem irq_scope_zero : InScope (pending 0) pc wAcc wCfg := by
  have hc := ((irq_ready 0).2.2 pc).trans (cfgPc 0)
  have old := scope 0
  refine ⟨hc,old.el0,old.nonsecure,old.kind,old.plain,?_,rfl,rfl,old.aa64el0,old.noA32,
    ?_,old.noSPE,?_,old.descMem⟩
  · decide +kernel
  · rw [accNS]; rfl
  · have present : (runVal (AArch64_GenerateDebugExceptions ()) (pending 0)).isSome = true := by
      decide +kernel
    obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp present
    exact ⟨⟨g,hg,Or.inr mde0⟩,rfl⟩

private theorem irq_scope (w : BitVec 32) : InScope (pending w) pc wAcc wCfg := by
  have kept : Release.WalkBytesKept (pending 0) (pending w) pc wAcc wCfg := by
    intro a ha i hi
    have h := bound (w := 0) ha
    change (SveWordExample.st w).mem.get? (a + i) = (SveWordExample.st 0).mem.get? (a + i)
    rw [SveWordExample.get?_st,SveWordExample.get?_st,SveWordExample.below w _ (by omega),
      SveWordExample.below 0 _ (by omega)]
  exact kept.scope irq_scope_zero rfl

private theorem irq_access (w : BitVec 32) : ifetchAcc (pending w) = some wAcc :=
  (SveWordExample.pending_access (t := pending w) (scope w) rfl rfl rfl).trans (access w)

end IsaWitness.Chip.GB10.SveSiteExample
