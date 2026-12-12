/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.Release.Premises.FetchAccMemory
import all IsaWitness.Chip.GB10.SveFetchTranslation
import all IsaWitness.Chip.GB10.SveFetchStart
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveWordRam
import all IsaWitness.Chip.Readiness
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
namespace IsaWitness.Chip.GB10.SveWordExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem ready_for_fetch (u : BitVec 32) : UserReadyCycle (st u) := by
  obtain ⟨_,_,_,emu,_,_,_⟩ := CycleL2Sat.Mapped.st_cfg (u := false)
  have inv := Ld1bRegistry.inv_setup (u := st u) 1 0 (-1) (some 123) rfl []
  refine CycleL2Cfg.gb10_userReadyCycle (st u) ?_ inv.1.1.2.2.1 ?_ rfl rfl (by change (-1 : Int) < 0; decide)
  · obtain ⟨i,a,b,c⟩ := vheWitnessMatches (-1)
    exact ⟨i,a,b,⟨c.paBits,c.pmuCounters,c.debugResources,c.zeroBlock⟩⟩
  · exact emu

private theorem aligned (u : BitVec 32) : (st u).regs._PC = 0#64 := rfl

private theorem cfg0 (u : BitVec 32) : cfgAt (st u) 0#64 = some wCfg :=
  (Ld1bRegistry.cfg_setup (u := st u) 1 0 (-1) (some 123) rfl 0#64).trans
    ((CntbRegistry.same_cfg _).trans cfg_eq)

private theorem access (u : BitVec 32) : ifetchAcc (st u) = some wAcc := by
  exact (Release.ifetchAcc_of_same_draw (t := st u) (SveFetchExample.fetch_scope false) rfl rfl rfl).trans
    (SveFetchExample.access false)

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

end IsaWitness.Chip.GB10.SveWordExample
