/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.SveStageOneEntry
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
import all IsaWitness.Chip.GB10.SveFetchTranslation
import all IsaWitness.Std.Release.Premises.AsyncRun
import all IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.Release.Premises.FetchAccMemory
import all IsaWitness.Chip.GB10.SveFetchStart
import all IsaWitness.Chip.Readiness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveLateExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private noncomputable def st (w : BitVec 32) : State :=
  {SveWordExample.st w with regs := Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs}

private theorem inv (w : BitVec 32) : ExecInvW [] (st w) (st w) :=
  Ld1bRegistry.inv_setup 0x25 4094 (-1) (some 0xab) rfl []

private theorem cfg (w : BitVec 32) (va : BitVec 64) :
    cfgAt (st w) va = cfgAt (SveWordExample.st w) va :=
  (Ld1bRegistry.cfg_setup (u := st w) 0x25 4094 (-1) (some 0xab) rfl va).trans
    (Ld1bRegistry.cfg_setup (u := SveWordExample.st w) 1 0 (-1) (some 123) rfl va).symm

private theorem ready (w : BitVec 32) : UserReadyCycle (st w) := by
  obtain ⟨_,_,_,emu,_,_,_⟩ := CycleL2Sat.Mapped.st_cfg (u := false)
  refine CycleL2Cfg.gb10_userReadyCycle (st w) ?_ (inv w).1.1.2.2.1 ?_ rfl rfl (by change (-1 : Int) < 0; decide)
  · obtain ⟨i,a,b,c⟩ := vheWitnessMatches (-1)
    exact ⟨i,a,b,⟨c.paBits,c.pmuCounters,c.debugResources,c.zeroBlock⟩⟩
  · exact emu


private theorem ram (w : BitVec 32) : Cycle.DataMemoryBacked (st w) := by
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
    have h := bigEndian_run_noNV2 k (st w) rfl rfl CntbRegistry.ready.aa64el0
      CntbRegistry.ready.noAArch32Above (inv w).1.1.2.1.1.2.2
    unfold Translate.runVal
    rw [h]
    change some (LdstKit.BigEnd.bigEnd0 (st w).regs) = some false
    exact congrArg some (by decide +kernel : LdstKit.BigEnd.bigEnd0 CntbRegistry.start.regs = false)

private theorem aligned (u : BitVec 32) : (st u).regs._PC = 0#64 := rfl

private theorem cfg0 (u : BitVec 32) : cfgAt (st u) 0#64 = some wCfg :=
  (Ld1bRegistry.cfg_setup (u := st u) 0x25 4094 (-1) (some 0xab) rfl 0#64).trans
    ((CntbRegistry.same_cfg _).trans cfg_eq)

private theorem no_pending (u : BitVec 32) (h : CycleEventsSat.pendCheck (st u) = true) :
    ∃ req s0 s1, UserView.cycleDraws (st u) = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1 := by
  unfold CycleEventsSat.pendCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h

private theorem premises (u : BitVec 32) : Mem.Store.MemPremises (st u) :=
  Ld1bRegistry.mem_setup 0x25 4094 (-1) (some 0xab) rfl

end IsaWitness.Chip.GB10.SveLateExample
