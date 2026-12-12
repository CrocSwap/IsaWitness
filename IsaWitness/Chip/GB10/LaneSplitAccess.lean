/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
public import IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Fetch.FetchWord

import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Chip.GB10.LaneSplitScope
import IsaWitness.Std.Arch.Memory.Internal.LoadRead2
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Arch.Memory.Defs.StoreProof
public import IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
public import IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
public import IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Defs.AccDesc
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.LaneSplitBaseWrite
import all IsaWitness.Chip.GB10.LaneSplitBaseWrite
public import IsaWitness.Chip.GB10.LaneSplitBaseAbort
import all IsaWitness.Chip.GB10.LaneSplitBaseAbort
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
public import IsaWitness.Chip.GB10.LaneSplitDescriptor
import all IsaWitness.Chip.GB10.LaneSplitDescriptor
import all IsaWitness.Std.Kit.LoadStore.SIMDStructure.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.Chip.GB10.LaneSplitReach
import all IsaWitness.Chip.GB10.LaneSplitReach
import all IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitStart
import all IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.Arch.Exception.Defs.RestoreCompose
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
public import IsaWitness.Chip.GB10.LaneSplitLatch
import all IsaWitness.Chip.GB10.LaneSplitLatch
import all IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
open IsaWitness.Std.Forms.SimdStructure
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.Mem
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 650000


private abbrev ad (x : State) (see : Int) (seed : AccessDescriptor) :=
  accASIMD0 .MemOp_LOAD false true seed (entered x see).regs

private theorem actualScope {f x dr} (hr : ReachExec image f x dr word) (see : Int)
    (seed : AccessDescriptor) {va : BitVec 64} (hv : cfgAt s1 va = some c1)
    {u : State} (hu : ExecInvW changes x u) :
    InScope u va (ad x see seed) c1 := by
  have he := entryInv hr see
  have hNonSec := he.1.1.1.2
  have ns : security0 (entered x see).regs = .SS_NonSecure := by
    unfold security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have ht : tmeFlag (entered x see).regs = false := by
    unfold tmeFlag
    rw [execInvW_featureAt_eq he]
    have hf : featureAt x.regs .FEAT_TME = false := by
      unfold featureAt
      rw [(reachExec_execInv startRW hr).2.2.2]
      decide +kernel
    rw [hf]; rfl
  obtain ⟨c,sc⟩ := inScope_of_execInvW (reachExec_execInv startRW hr).2.1 hu va
    (ad x see seed) he.1.1.1.1.user.el0 ns (.inr rfl) ⟨ht,rfl,rfl,rfl,rfl,rfl⟩
  have eq : cfgAt u va = some c1 := (hu.1.1.2.2.2.2.1 va).trans ((control hr va).trans
    ((Translate.Proof.cfgAt_regs_only beforeX image _ rfl).trans ((beforeW.2.2.2.2.1 _).trans hv)))
  cases Option.some.inj (sc.cfg.symm.trans eq)
  exact sc

private theorem imageFault (a : Translate.Alt)
    (ha : a ∈ (translate c1 (memOf image) (accessOf simd true) 0x1000#64).alts) :
    ∃ k l, a.outcome = .fault k l := by
  rw [imageMem] at ha
  have all : (translate c1 imagePhys (accessOf simd true) 0x1000#64).alts.all faulted = true := by decide +kernel
  have ok := List.all_eq_true.mp all a ha
  unfold faulted at ok
  split at ok
  · exact ⟨_, _, by assumption⟩
  · contradiction

private theorem imageOK {a : Translate.Alt}
    (ha : a ∈ (translate c1 (memOf image) (accessOf simd true) 0xff8#64).alts) :
    (∃ atts ng gp, a.outcome = .ok 0x20ff8 atts ng gp) ∧ a.update = none := by
  rw [imageMem] at ha
  have all : (translate c1 imagePhys (accessOf simd true) 0xff8#64).alts.all
      (fun a => okAtP 0x20ff8 a && a.update.isNone) = true := by decide +kernel
  have h := List.all_eq_true.mp all a ha
  simp only [Bool.and_eq_true] at h
  obtain ⟨ok, hu⟩ := h
  refine ⟨?_, Option.isNone_iff_eq_none.mp hu⟩
  unfold okAtP at ok
  cases e : a.outcome with
  | ok pa attrs ng gp =>
    rw [e] at ok
    simp at ok
    subst pa
    exact ⟨_, _, _, rfl⟩
  | fault => rw [e] at ok; cases ok


public theorem accessSat (see : Int) :
    ∃ s c a f x dr u, S3Hyp fullInventory s c a ∧ ReachExec s f x dr word ∧
      u.regs = Register.SEE.set see x.regs ∧ u.mem = s.mem ∧
      ∃ cfg, ∀ seed, let ac := accASIMD0 .MemOp_LOAD false true seed u.regs
                     InScope u 0xff8#64 ac cfg ∧ InScope u 0x1000#64 ac cfg ∧
                     ∀ alt ∈ (translate cfg (memOf s) (accessOf ac true) 0x1000#64).alts,
                       ∃ k l, alt.outcome = .fault k l := by
  obtain ⟨f,x,dr,hr,hm,_⟩ := arrival
  refine ⟨image,MappedRW.wCfg,MappedRW.wAcc,f,x,dr,entered x see,startRW,hr,rfl,hm,c1,?_⟩
  intro seed
  exact ⟨actualScope hr see seed firstScope.cfg (entryInv hr see),
    actualScope hr see seed nextScope.cfg (entryInv hr see),imageFault⟩
end IsaWitness.Chip.GB10.LaneSplit

