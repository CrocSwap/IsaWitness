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
set_option maxHeartbeats 450000

private noncomputable def afterX : State := {s1 with regs := writeX64 1#5 0xff8#64 s1.regs}
private noncomputable def beforeX : State := {initial with regs := writeX64 1#5 0xff8#64 initial.regs}
private noncomputable abbrev desc (seed : AccessDescriptor) :=
  accASIMD0 .MemOp_LOAD false true seed beforeX.regs

private theorem baseW {s : State} (h : ExecW s1 s) :
    ExecW s1 {s with regs := writeX64 1#5 0xff8#64 s.regs} := by
  apply execW_set (fun _ => writeX64 1#5 0xff8#64) (xFp 1#5) _ (fun _ => x_frames _ _) s h
  change ∀ l ∈ [Loc.gpr 1], l ∈ s3DataLocs
  simp only [List.mem_singleton, forall_eq]
  decide +kernel

private theorem beforeW : ExecW s1 beforeX := baseW initialW
private theorem afterW : ExecW s1 afterX := baseW s1_inv.1.1

private theorem descData (seed : AccessDescriptor) : DataLoadAcc (desc seed) :=
  ⟨Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem descPlain (seed : AccessDescriptor) :
    ((desc seed).acqsc || (desc seed).acqpc || (desc seed).relsc) = false := rfl

private theorem descScope {s : State} {va : BitVec 64} (seed : AccessDescriptor)
    (h : InScope s va simd c1) : InScope s va (desc seed) c1 :=
  ⟨h.cfg,h.el0,h.nonsecure,h.kind,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.s1on,h.execEL0,h.aarch64,
    h.aa64el0,h.noA32,h.curSS,h.noSPE,h.debugQuiet,h.descMem⟩

private theorem beforeScope (seed : AccessDescriptor) :
    InScope beforeX 0xff8#64 (desc seed) c1 := by
  apply descScope
  exact ⟨(beforeW.2.2.2.2.1 _).trans firstScope.cfg, firstScope.el0, firstScope.nonsecure,
    firstScope.kind, firstScope.plain, by decide +kernel, firstScope.execEL0, firstScope.aarch64,
    firstScope.aa64el0, firstScope.noA32, firstScope.curSS, firstScope.noSPE, firstScope.debugQuiet, by
      have im : memOf beforeX = memOf s1 := rfl
      have imm : beforeX.mem = s1.mem := rfl
      rw [im,imm]
      exact firstScope.descMem⟩

private theorem afterScope (seed : AccessDescriptor) :
    InScope afterX 0x1000#64 (desc seed) c1 := by
  apply descScope
  exact ⟨(afterW.2.2.2.2.1 _).trans nextScope.cfg, firstScope.el0, firstScope.nonsecure,
    firstScope.kind, firstScope.plain, by decide +kernel, firstScope.execEL0, firstScope.aarch64,
    firstScope.aa64el0, firstScope.noA32, firstScope.curSS, firstScope.noSPE, firstScope.debugQuiet, by
      have im : memOf afterX = memOf s1 := rfl
      have imm : afterX.mem = s1.mem := rfl
      rw [im,imm]
      exact nextScope.descMem⟩

public theorem baseSat : ∃ (s : State) (c : Cfg), (projRegs s).vlow 0 = 1#128 ∧
    rd64 1#5 s.regs = 0xff8#64 ∧ ∀ seed,
    InScope s 0xff8#64 (accASIMD0 .MemOp_LOAD false true seed s.regs) c :=
  ⟨beforeX,c1,by decide +kernel,by decide +kernel,beforeScope⟩

end IsaWitness.Chip.GB10.LaneSplit

