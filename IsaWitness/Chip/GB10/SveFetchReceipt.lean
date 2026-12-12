/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.SveReachFetch
import IsaWitness.Chip.GB10.SveFetchSuccess
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveFetchTranslation
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Chip.GB10.DcMappedSat
import all IsaWitness.Chip.GB10.SveFetchRam
import all IsaWitness.Chip.GB10.SveFetchCheck
import all IsaWitness.Chip.GB10.SveFetchStart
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
namespace IsaWitness.Chip.GB10.SveFetchExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Kit.Closure.WKeep (W)

private theorem fetch_view (u : Bool) :
    fetchWord? (st u) (st u).regs._PC = some (instruction u) := by
  have result0 : okResult (translate wCfg (memOf (st u)) fetchAccess 0#64) = some (0x20000, none) := by
    obtain ⟨ats,ng,gp,heq⟩ := fetch_ok u
    obtain ⟨a', _, _, ha', _, hfa', _, _⟩ := ifetchAcc_run acc_eq
    rw [ha'] at hfa'
    rw [← hfa']
    unfold okResult
    rw [heq]
  have word : Cycle.readWordLE (st u).mem 0x20000 = instruction u := by
    simp only [Cycle.readWordLE, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get?_st]
    cases u <;> decide +kernel
  rw [aligned,← word]
  exact fetchWord_readWordLE (st u) 0#64 wCfg 0x20000 none (cfg0 u) (by decide) result0
    (by intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
    (by intro i hi; exact (backed (u := u) (0x20000 + i) (Or.inr (by omega))).1)

private theorem receipt (u : Bool) :
    ∃ sF sX drawn, ReachExec (st u) sF sX drawn (instruction u) := by
  have H := hyp u
  obtain ⟨req,s0,s1,hd,hp⟩ := no_pending u
  obtain ⟨s4,drawn,rf⟩ := sve_reach_fetch H hd hp
  obtain ⟨sF,sX,reach⟩ := sve_fetch_success H rf (by rw [aligned]; rfl) (fetch_view u)
  exact ⟨sF,sX,drawn,reach⟩

end IsaWitness.Chip.GB10.SveFetchExample
