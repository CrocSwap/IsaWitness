/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/- Use the configured top-byte ignore for instruction fetch. This keeps
the page-table walk and data addresses fixed while admitting positive
roster offsets. Each offset will have its own relocation base. -/
private abbrev pc := 0x0100000000000000#64

private noncomputable def image (w : BitVec 32) : State :=
  let t := SveWordExample.st w
  {t with regs := {t.regs with _PC := pc}}

private theorem pcFrame : Footprint.Frames [.field ._PC] (fun r => {r with _PC := pc}) := by
  intro r
  rfl

private theorem agree (w : BitVec 32) {ls : List Loc}
    (d : ∀ k ∈ ls, ∀ l ∈ [.field ._PC], LocAlg.overlap k l = false) :
    Agree ls (SveWordExample.st w).regs (image w).regs :=
  fun k hk => LocAlg.agreeAt_symm (LocAlg.frames_unchanged pcFrame (d k hk) _)

private theorem inv (w : BitVec 32) : ExecInvW [] (image w) (image w) := by
  obtain ⟨h1,h2,h3,h4,_⟩ := (Ld1bRegistry.inv_setup (u := SveWordExample.st w) 1 0 (-1) (some 123) rfl []).1.1
  have next := cycleExecReady_frames_disjoint _ _ pcFrame (SveWordExample.st w) (by decide +kernel) h1
  refine execInvW_start [] _ (Decode.cycleExecReady_sameRegs rfl next) ?_
    (kmc_of_agree (agree w (by decide +kernel)) h3) h4
  exact execFrame_frames_disjoint _ _ pcFrame (by decide +kernel) _ h2

private theorem cfg (w : BitVec 32) (va : BitVec 64) :
    cfgAt (image w) va = cfgAt (SveWordExample.st w) va :=
  ArchFacts.cfgAtControlLocal _ _ va (agree w (by decide +kernel))

private theorem cfgPc (w : BitVec 32) : cfgAt (image w) pc = some wCfg :=
  (cfg w pc).trans ((cfgAt_sameVARange _ pc 0#64 (by decide)).trans (SveWordExample.cfg0 w))

private theorem ready (w : BitVec 32) : UserReadyCycle (image w) := by
  obtain ⟨_,_,_,emu,_,_,_⟩ := CycleL2Sat.Mapped.st_cfg (u := false)
  refine CycleL2Cfg.gb10_userReadyCycle (image w) ?_ (inv w).1.1.2.2.1 ?_ rfl rfl (by change (-1 : Int) < 0; decide)
  · obtain ⟨i,a,b,c⟩ := vheWitnessMatches (-1)
    exact ⟨i,a,b,⟨c.paBits,c.pmuCounters,c.debugResources,c.zeroBlock⟩⟩
  · exact emu

open SveWordExample

private theorem ram (w : BitVec 32) : Cycle.DataMemoryBacked (image w) := by
  have old := SveWordExample.ram (u := w)
  refine ⟨fun va => by rw [cfg]; exact old.cfg va, ?_, ?_, ?_, ?_⟩
  · intro va c hc
    exact old.walkBacked va c ((cfg w va).symm.trans hc)
  · intro va c hc
    exact old.pageBacked va c ((cfg w va).symm.trans hc)
  · intro va c hc a nf wr alt ha pa attrs ng gp outcome va' c' hc'
    exact old.tablesProtected va c ((cfg w va).symm.trans hc) a nf wr alt ha pa attrs ng gp outcome
      va' c' ((cfg w va').symm.trans hc')
  · intro k
    have h := bigEndian_run_noNV2 k (image w) rfl rfl CntbRegistry.ready.aa64el0
      CntbRegistry.ready.noAArch32Above (inv w).1.1.2.1.1.2.2
    unfold Translate.runVal
    rw [h]
    change some (LdstKit.BigEnd.bigEnd0 (image w).regs) = some false
    exact congrArg some (by decide +kernel : LdstKit.BigEnd.bigEnd0 CntbRegistry.start.regs = false)

end IsaWitness.Chip.GB10.SveSiteExample
