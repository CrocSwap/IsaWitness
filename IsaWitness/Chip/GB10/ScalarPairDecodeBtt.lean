/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ScalarPairDecodeBttSources
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarPairDecodeBtt
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairIndexNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairIndexNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.LdpswNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdpswNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.Forms.LoadStore.Pair.LdpPost
import all IsaWitness.Std.Forms.LoadStore.Pair.LdpPre
import all IsaWitness.Std.Forms.LoadStore.Pair.StpPost
import all IsaWitness.Std.Forms.LoadStore.Pair.StpPre
import all IsaWitness.Std.Forms.LoadStore.Pair.LdpswOffset
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexNoME
public import IsaWitness.Std.Forms.LoadStore.Pair.LdpPost
public import IsaWitness.Std.Forms.LoadStore.Pair.StpPre
public import IsaWitness.Std.Forms.LoadStore.Pair.LdpPre
public import IsaWitness.Std.Forms.LoadStore.Pair.StpPost

import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import IsaWitness.Std.Arch.LoadStore.PairDecode
import IsaWitness.Std.Base.Draw

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

open IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 1600000
open Forms.LoadStore.LdpPost in
theorem ldpPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexLoadReady x.Rn (dsz x) (offset x) true (pairBaseState cut) (pairLoadAccess (tc x) cut))
    (earlyBti : TakenBtiEdge (indexedEodState 1208 (ovWB x) (loadDecodeState form [] s)))
    (bodyBti : TakenBtiEdge (pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  IsaWitness.Std.UserView.Decode.ldpPost_btt x s ready step lse stack memory earlyBti bodyBti

open Forms.LoadStore.LdpPre in
theorem ldpPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexLoadReady x.Rn (dsz x) (offset x) false (pairBaseState cut) (pairLoadAccess (tc x) cut))
    (earlyBti : TakenBtiEdge (indexedEodState 1208 (ovWB x) (loadDecodeState form [] s)))
    (bodyBti : TakenBtiEdge (pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  IsaWitness.Std.UserView.Decode.ldpPre_btt x s ready step lse stack memory earlyBti bodyBti

open Forms.LoadStore.StpPost in
theorem stpPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexStoreReady x.Rn x.Rt x.Rt2 (dsz x) (offset x) true rtU (pairBaseState cut)
          (pairStoreAccess (tc x) cut))
    (bti : TakenBtiEdge (indexedEodState 1209 (ovST x) (loadDecodeState form [] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  IsaWitness.Std.UserView.Decode.stpPost_btt x s ready step lse stack memory bti

open Forms.LoadStore.StpPre in
theorem stpPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexStoreReady x.Rn x.Rt x.Rt2 (dsz x) (offset x) false rtU (pairBaseState cut)
          (pairStoreAccess (tc x) cut))
    (bti : TakenBtiEdge (indexedEodState 1209 (ovST x) (loadDecodeState form [] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  IsaWitness.Std.UserView.Decode.stpPre_btt x s ready step lse stack memory bti

open Forms.LoadStore.LdpswOffset in
theorem ldpswOffset_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn (pairBaseState (ldpswEntryState x s)))
    (memory : let cut := ldpswEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ base before, SimdMemoryAddress x.Rn (pairBaseState cut) base before →
        SignedPairReadReady (base + offset x) (pairLoadAccess (tc x) cut) before)
    (bti : TakenBtiEdge (ldpswEntryState x s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  IsaWitness.Std.UserView.Decode.ldpswOffset_btt x s ready step stack memory bti

end IsaWitness.Chip.GB10
end
