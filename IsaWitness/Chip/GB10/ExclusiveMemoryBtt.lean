/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ExclusiveMemoryLiveness
import all IsaWitness.Chip.GB10.ExclusiveMemoryLiveness
public import IsaWitness.Chip.GB10.ReleaseMemoryExecuteBtt
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexedMemoryBtt
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferNoME
import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusivePayloadNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Chip.GB10.ScalarIndexLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.STXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.STXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMemoryBtt

public import IsaWitness.Chip.GB10.OrderedExclusiveBranchScope

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.ExclStoreCU IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Exclusive

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open IsaWitness.Std.UserView.Btt IsaWitness.Std.MemStep
set_option maxHeartbeats 1600000
theorem gb10_ldxr_btt {real : Type} [SailReal real] (x : LDXR.Fields) (s : State)
    (ready : UserReady LDXR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveLoadRelease x.Rn (dbytes (LDXR.dsz x)) false cut) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDXR.encode x)) s :=
  Decode.ldxr_branch_btt gb10ExclusiveMemoryBranchScope x s ready step encoding matched backing

theorem gb10_ldaxr_btt {real : Type} [SailReal real] (x : LDAXR.Fields) (s : State)
    (ready : UserReady LDAXR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDAXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveLoadRelease x.Rn (dbytes (LDAXR.dsz x)) true cut) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDAXR.encode x)) s :=
  Decode.ldaxr_branch_btt gb10ExclusiveMemoryBranchScope x s ready step encoding matched backing

theorem gb10_stxr_btt {real : Type} [SailReal real] (x : STXR.Fields) (s : State)
    (ready : UserReady STXR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := exclusiveStoreEodState x.Rn x.Rs x.Rt (loadDecodeState STXR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveStoreRelease x.Rn (dbytes (STXR.dsz x)) false
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STXR.encode x)) s :=
  Decode.stxr_branch_btt gb10ExclusiveMemoryBranchScope x s ready step encoding matched backing

theorem gb10_stlxr_btt {real : Type} [SailReal real] (x : STLXR.Fields) (s : State)
    (ready : UserReady STLXR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := exclusiveStoreEodState x.Rn x.Rs x.Rt (loadDecodeState STLXR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveStoreRelease x.Rn (dbytes (STLXR.dsz x)) true
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STLXR.encode x)) s :=
  Decode.stlxr_branch_btt gb10ExclusiveMemoryBranchScope x s ready step encoding matched backing


end IsaWitness.Chip.GB10
end
