/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveOtherSites
import all IsaWitness.Chip.GB10.SveOtherSites
import all IsaWitness.Chip.GB10.SveSiteQuiet
public import IsaWitness.Chip.GB10.SveSiteSat
import all IsaWitness.Chip.GB10.SveSiteSat
import all IsaWitness.Chip.GB10.SveSiteImage
import all IsaWitness.Chip.GB10.SveSiteFetch
import all IsaWitness.Chip.GB10.SveSitePremises
import all IsaWitness.Chip.GB10.SveSiteCheck
import all IsaWitness.Chip.GB10.SveStageOneByte
public import IsaWitness.Chip.GB10.SveStageOneEntry
import all IsaWitness.Std.Kit.Translate.Internal.View
import IsaWitness.Chip.GB10.SveReachFetch
import IsaWitness.Chip.GB10.SveFetchSuccess
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveWordBytes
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

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10
open SveSiteExample IsaWitness.Chip
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Kit.Closure.WKeep (W)


public theorem sve_other_ready (w : BitVec 32)
    (hw : w ∈ [0x05e03800,0x25d8e3e0,0xa4004000,0xe4004000]) :
    ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      s.regs._PC = 0x0100000000000000#64 ∧ sX.mem = s.mem ∧
      s.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 } := by
  obtain ⟨sF,sX,drawn,reach⟩ := receipt w (SveSiteExample.other_quiet w hw)
  refine ⟨image w,sF,sX,wCfg,wAcc,drawn,hyp w,premises w,(vheWitnessMatches (-1)).full,fetch_view w,reach,rfl,?_,rfl⟩

  have result0 : okResult (translate wCfg (memOf (image w)) fetchAccess SveSiteExample.pc) = some (0x20000, none) := by
    obtain ⟨ats,ng,gp,heq⟩ := fetch_ok w
    obtain ⟨a', _, _, ha', _, hfa', _, _⟩ := ifetchAcc_run acc_eq
    rw [ha'] at hfa'
    rw [← hfa']
    unfold okResult
    rw [heq]
  obtain ⟨⟨pa,u,tr,mem⟩,_⟩ := sve_stage_one_entry (hyp w) reach (by rw [aligned]; rfl) (fetch_view w)
  rw [aligned,result0] at tr
  cases tr
  exact mem

end IsaWitness.Chip.GB10
