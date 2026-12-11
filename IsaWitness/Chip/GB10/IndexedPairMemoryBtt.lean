/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ScalarPairDecodeBtt
public import IsaWitness.Chip.GB10.PairIndexLiveness
import all IsaWitness.Chip.GB10.PairIndexLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairIndexNoME
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Chip.GB10.ScalarIndexLiveness

import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.ScalarIndexLiveness
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairIndexNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
public import IsaWitness.Chip.GB10.GprPairBranchScope

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
open Forms.LoadStore.LdpPost in
/-- GB10 post-indexed LDP executes the checked RAM transfers and actual exception paths. -/
theorem gb10_ldpPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairReadReleaseBacking atRead base (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldpPost_branch_btt gb10GprPairBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StpPre in
/-- GB10 pre-indexed STP uses the checked RAM chunks after the actual source draws. -/
theorem gb10_stpPre_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairStoreReleaseScope atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.stpPre_branch_btt gb10GprPairBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdpPre in
/-- GB10 pre-indexed LDP executes the checked RAM transfers and actual exception paths. -/
theorem gb10_ldpPre_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairReadReleaseBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldpPre_branch_btt gb10GprPairBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StpPost in
/-- GB10 post-indexed STP uses the checked RAM chunks after the actual source draws. -/
theorem gb10_stpPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairStoreReleaseScope atWrite base (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.stpPost_branch_btt gb10GprPairBranchScope x s ready step encoding matched scope

end IsaWitness.Chip.GB10
end
