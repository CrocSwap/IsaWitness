/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarPairMemoryBtt
public import IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairAlignedCross
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME

import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
import IsaWitness.Std.Arch.Memory.Internal.StorePair
public import IsaWitness.Chip.GB10.GprPairBranchScope

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit IsaWitness.Std.Exception
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open Forms.LoadStore.LdpOffset in
theorem gb10_ldpOffset_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := ldpEntryState x s
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairReadReleaseBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldpOffset_branch_btt gb10GprPairBranchScope x s ready step encoding matched backing

open Forms.LoadStore.StpOffset in
theorem gb10_stpOffset_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := loadDecodeState form [] s
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 baseRead)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairStoreReleaseScope atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.stpOffset_branch_btt gb10GprPairBranchScope x s ready step encoding matched scope

end IsaWitness.Chip.GB10
end
