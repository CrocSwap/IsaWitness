/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
public import IsaWitness.Chip.GB10.SveFetchBacking
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Proof.S3Slice
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Closure.WKeep (W)
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section

set_option maxRecDepth 16000
theorem sve_late_cfg {s sF sX u : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : SveFetchHyp s c acc) (hReach : ReachExec s sF sX drawn w)
    (init : s.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs)
    (hr : u.regs = Register.SEE.set see sX.regs) (va : BitVec 64) :
    Translate.cfgAt u va = Translate.cfgAt CntbRegistry.start va := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨-, -, -, -, -, -, hCfg4, -⟩ := sve_s4_chain s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨_, _, hRegsF, hStepF, -⟩ := sve_fetchInstr_ok_facts s c acc H H.hnoReset H.noResidual
    H.hnoIllegal H.syncCfg H.nonSecure s4 drawn hRF _ sF hFetch
  have hCfgX : ∀ va, Translate.cfgAt sX va = Translate.cfgAt s va := fun va =>
    (ArchFacts.cfgAtControlLocal sF sX va (agree_transCtl_userMid sF sX w hStepF hMid)).trans
      ((ArchFacts.cfgAtControlLocal s4 sF va (by rw [hRegsF]; exact agree_transCtl_fetchRegs s4)).trans (hCfg4 va))
  have f : Footprint.Frames [.bInt .SEE] (Register.SEE.set see) := by
    intro r
    simp only [Footprint.restore,List.foldl,Loc.copy,Register.SEE,Regs.ref_Int]
    congr 1
    funext k
    by_cases h : k = .SEE <;> simp [h]
  have ag {ls : List Loc} (d : ∀ k ∈ ls, ∀ l ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap k l = false) :
      Agree ls sX.regs u.regs := by
    rw [hr]
    exact fun k hk => LocAlg.agreeAt_symm (LocAlg.frames_unchanged f (d k hk) sX.regs)
  exact (ArchFacts.cfgAtControlLocal sX u va (ag (by decide +kernel))).trans
    ((hCfgX va).trans (Ld1bRegistry.cfg_setup 0x25 4094 (-1) (some 0xab) init va))

end
end IsaWitness.Chip.GB10
