/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSitePending
import all IsaWitness.Chip.GB10.SveSitePendingView
import all IsaWitness.Chip.GB10.SveSitePremises
import all IsaWitness.Chip.GB10.SveSiteImage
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

import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Model.UserView.LocAlg
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveSiteExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

open IsaWitness.Std.Regime IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
public theorem irq_ram (w : BitVec 32) : Cycle.DataMemoryBacked (pending w) := by
  have cfg := (irq_ready w).2.2
  have hb := ram w
  refine ⟨fun va => (cfg va).symm ▸ hb.cfg va,?_,?_,?_,?_⟩
  · intro va c hc
    exact hb.walkBacked va c ((cfg va).symm.trans hc)
  · intro va c hc
    exact hb.pageBacked va c ((cfg va).symm.trans hc)
  · intro va c hc a hf hw alt ha pa attrs ng gp ho va2 c2 hc2
    exact hb.tablesProtected va c ((cfg va).symm.trans hc) a hf hw alt ha pa attrs ng gp ho
      va2 c2 ((cfg va2).symm.trans hc2)
  · intro k
    have h := bigEndian_run_noNV2 k (pending w) rfl rfl CntbRegistry.ready.aa64el0 CntbRegistry.ready.noAArch32Above (inv w).1.1.2.1.1.2.2
    unfold Translate.runVal
    rw [h]
    change some (LdstKit.BigEnd.bigEnd0 (pending w).regs) = some false
    exact congrArg some (by decide +kernel : LdstKit.BigEnd.bigEnd0 CntbRegistry.start.regs = false)

public theorem irq_mem (w : BitVec 32) : Mem.Store.MemPremises (pending w) := by
  have h := premises w
  refine ⟨h.lse2,h.noMTE2,?_⟩
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp ((ram w).cfg 0#64)
  obtain ⟨_,old⟩ := Translate.Proof.cfgAt_facts hc
  obtain ⟨_,facts⟩ := Translate.Proof.cfgAt_facts (((irq_ready w).2.2 0#64).trans hc)
  have r := (inv w).1.1.1.1.user
  have ha := h.noAlignCheck
  rw [alignmentEnforced_of_regime r.el0 r.noAArch32Above old.v1 old.regime] at ha
  rw [alignmentEnforced_of_regime (t := pending w) r.el0 r.noAArch32Above facts.v1 facts.regime]
  exact ha

end IsaWitness.Chip.GB10.SveSiteExample
