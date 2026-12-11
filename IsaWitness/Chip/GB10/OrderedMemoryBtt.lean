/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
public import IsaWitness.Chip.GB10.OrderedMemoryLiveness
import all IsaWitness.Chip.GB10.OrderedMemoryLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTransferNoME
import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTransferNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Std.Forms.LoadStore.Ordered.LDAR
public import IsaWitness.Std.Forms.LoadStore.Ordered.LDARB
public import IsaWitness.Std.Forms.LoadStore.Ordered.STLR
public import IsaWitness.Std.Forms.LoadStore.Ordered.STLRB
import all IsaWitness.Std.Forms.LoadStore.Ordered.LDAR
import all IsaWitness.Std.Forms.LoadStore.Ordered.LDARB
import all IsaWitness.Std.Forms.LoadStore.Ordered.STLR
import all IsaWitness.Std.Forms.LoadStore.Ordered.STLRB
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemoryBtt

public import IsaWitness.Chip.GB10.OrderedExclusiveBranchScope

public section
open IsaWitness.Std.UserView.Btt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception
open IsaWitness.Std.Forms.LoadStore.Ordered

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem gb10_ldar_btt {real : Type} [SailReal real] (x : LDAR.Fields) (s : State)
    (ready : UserReady LDAR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDAR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprReadReleaseBacking before va (dbytes (LDAR.dsz x))
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDAR.encode x)) s :=
  Decode.ldar_branch_btt gb10OrderedMemoryBranchScope x s ready step encoding matched backing

theorem gb10_ldarb_btt {real : Type} [SailReal real] (x : LDARB.Fields) (s : State)
    (ready : UserReady LDARB.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDARB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprReadReleaseBacking before va (dbytes 8)
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDARB.encode x)) s :=
  Decode.ldarb_branch_btt gb10OrderedMemoryBranchScope x s ready step encoding matched backing

theorem gb10_stlr_btt {real : Type} [SailReal real] (x : STLR.Fields) (s : State)
    (ready : UserReady STLR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState STLR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprStoreReleaseScope before (BitVec.addInt va 0) (dbytes (STLR.dsz x))
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STLR.encode x)) s :=
  Decode.stlr_branch_btt gb10OrderedMemoryBranchScope x s ready step encoding matched backing

theorem gb10_stlrb_btt {real : Type} [SailReal real] (x : STLRB.Fields) (s : State)
    (ready : UserReady STLRB.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState STLRB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprStoreReleaseScope before (BitVec.addInt va 0) (dbytes 8)
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STLRB.encode x)) s :=
  Decode.stlrb_branch_btt gb10OrderedMemoryBranchScope x s ready step encoding matched backing

end IsaWitness.Chip.GB10
end
