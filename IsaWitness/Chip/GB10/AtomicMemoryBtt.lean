/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.AtomicMemoryLiveness
public import IsaWitness.Chip.GB10.AtomicMemoryBranchScope
import all IsaWitness.Chip.GB10.AtomicMemoryLiveness
public import IsaWitness.Chip.GB10.ReleaseMemoryExecuteBtt
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexedMemoryBtt
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferNoME
import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME
import IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.ScalarIndexLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.MemFeatureGate
public import IsaWitness.Std.Forms.LoadStore.Atomic.CAS
public import IsaWitness.Std.Forms.LoadStore.Atomic.SWP
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDADD
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDCLR
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDEOR
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDSET
import all IsaWitness.Std.Forms.LoadStore.Atomic.CAS
import all IsaWitness.Std.Forms.LoadStore.Atomic.SWP
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDADD
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDCLR
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDEOR
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDSET
public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryBtt

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.LdstKit.MemFeatureGate IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Atomic

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open IsaWitness.Std.UserView.Btt IsaWitness.Std.MemStep
set_option maxHeartbeats 1600000
theorem gb10_cas_btt {real : Type} [SailReal real] (x : CAS.Fields) (s : State)
    (ready : UserReady CAS.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState CAS.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4027 cut) va before →
        AtomicReleaseBacking before va (dbytes (CAS.dsz x))
          (atomicAccess .MemAtomicOp_CAS (x.L == 1#1)
            (x.o0 == 1#1) (x.Rn.toNat != 31) 4027 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CAS.encode x)) s :=
  Decode.cas_branch_btt gb10AtomicMemoryBranchScope x s ready step encoding matched backing

theorem gb10_swp_btt {real : Type} [SailReal real] (x : SWP.Fields) (s : State)
    (ready : UserReady SWP.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState SWP.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 5017 cut) va before →
        AtomicReleaseBacking before va (dbytes (SWP.dsz x))
          (atomicAccess .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 5017 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (SWP.encode x)) s :=
  Decode.swp_branch_btt gb10AtomicMemoryBranchScope x s ready step encoding matched backing

theorem gb10_ldadd_btt {real : Type} [SailReal real] (x : LDADD.Fields) (s : State)
    (ready : UserReady LDADD.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4368 (loadDecodeState LDADD.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDADD.dsz x))
          (atomicAccess AtomicOp.add.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDADD.encode x)) s :=
  Decode.ldadd_branch_btt gb10AtomicMemoryBranchScope x s ready step encoding matched backing

theorem gb10_ldclr_btt {real : Type} [SailReal real] (x : LDCLR.Fields) (s : State)
    (ready : UserReady LDCLR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4371 (loadDecodeState LDCLR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDCLR.dsz x))
          (atomicAccess AtomicOp.clr.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDCLR.encode x)) s :=
  Decode.ldclr_branch_btt gb10AtomicMemoryBranchScope x s ready step encoding matched backing

theorem gb10_ldeor_btt {real : Type} [SailReal real] (x : LDEOR.Fields) (s : State)
    (ready : UserReady LDEOR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4374 (loadDecodeState LDEOR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDEOR.dsz x))
          (atomicAccess AtomicOp.eor.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDEOR.encode x)) s :=
  Decode.ldeor_branch_btt gb10AtomicMemoryBranchScope x s ready step encoding matched backing

theorem gb10_ldset_btt {real : Type} [SailReal real] (x : LDSET.Fields) (s : State)
    (ready : UserReady LDSET.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4377 (loadDecodeState LDSET.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDSET.dsz x))
          (atomicAccess AtomicOp.set.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDSET.encode x)) s :=
  Decode.ldset_branch_btt gb10AtomicMemoryBranchScope x s ready step encoding matched backing


end IsaWitness.Chip.GB10
end
