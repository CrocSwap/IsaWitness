/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveSiteQuiet
public import IsaWitness.Chip.GB10.SveSiteSat
import all IsaWitness.Chip.GB10.SveSiteSat
import all IsaWitness.Chip.GB10.SveSiteImage
import all IsaWitness.Chip.GB10.SveSiteFetch
import all IsaWitness.Chip.GB10.SveSitePremises
import all IsaWitness.Chip.GB10.SveSiteCheck
import all IsaWitness.Chip.GB10.SveStageOneByte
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

public import IsaWitness.Chip.GB10.SveStageOneData
import all IsaWitness.Chip.GB10.SveWordQuiet
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10
open SveSiteExample IsaWitness.Chip
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Kit.Closure.WKeep (W)


public theorem sve_site_mapped_byte (w : BitVec 32)
    (hw : w ∈ [0xa400a020#32,0xe400e000]) :
    ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      sX.mem = s.mem ∧ s.mem.get? 0x20000 = some (w.extractLsb' 0 8) ∧
      s.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 } ∧
      sX.regs.gpr = s.regs.gpr ∧ sX.regs._P = s.regs._P ∧ sX.regs._Z = s.regs._Z ∧
      ∀ (u : State) (see : Int), u.regs = Register.SEE.set see sX.regs → u.mem = sX.mem →
        cfgAt u 0#64 = some c ∧
        okResult (translate c (memOf u) Mem.Store.readAccess 0#64) = some (0x20000, none) ∧
        okResult (translate c (memOf u)
          {fetch := false, read := false, write := true, aligned := true} 0#64) = some (0x20000, none) := by
  have validW := SveSiteExample.sve_word_valid w (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl <;> decide +kernel)
  obtain ⟨sF,sX,drawn,reach⟩ := receipt w validW
  have result0 : okResult (translate wCfg (memOf (image w)) fetchAccess SveSiteExample.pc) = some (0x20000, none) := by
    obtain ⟨ats,ng,gp,heq⟩ := fetch_ok w
    obtain ⟨a', _, _, ha', _, hfa', _, _⟩ := ifetchAcc_run acc_eq
    rw [ha'] at hfa'
    rw [← hfa']
    unfold okResult
    rw [heq]
  obtain ⟨mem,cfg,g,p,z⟩ := sve_stage_one_data (hyp w) reach
    (by rw [aligned]; rfl) (fetch_view w) (pa := 0x20000) (by rw [aligned]; exact result0)
  refine ⟨image w,sF,sX,wCfg,wAcc,drawn,hyp w,premises w,(vheWitnessMatches (-1)).full,
    fetch_view w,reach,mem,?_,rfl,g,p,z,?_⟩
  · change (SveWordExample.st w).mem.get? 0x20000 = _
    rw [SveWordExample.get?_st]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl <;> decide +kernel
  intro u see hr hm
  have phys : memOf u = memOf (image w) := by unfold memOf; rw [hm,mem]
  rw [cfg_see hr,cfg,phys]
  exact ⟨(SveSiteExample.cfg w 0#64).trans (SveWordExample.cfg0 w),byte_map w _ (.inl rfl),byte_map w _ (.inr rfl)⟩

end IsaWitness.Chip.GB10
