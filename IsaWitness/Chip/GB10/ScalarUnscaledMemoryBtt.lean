/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarUnscaledMemoryBtt

import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
public import IsaWitness.Chip.GB10.ScalarMemoryBranchScope
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarUnscaledBranchBtt

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open Forms.LoadStore.Ldur in
theorem gb10_ldur_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let decoded := loadDecodeState form [4616, 4617, 4618] s
      let atBase := loadBaseState 4614 4615 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldur_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched backing

open Forms.LoadStore.Ldurb in
theorem gb10_ldurb_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4619, 4620, 4621] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldurb_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.Ldurh in
theorem gb10_ldurh_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4622, 4623, 4624] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldurh_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.Ldursh in
theorem gb10_ldursh_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4628, 4629, 4630] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldursh_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.Ldursw in
theorem gb10_ldursw_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4631, 4632, 4633] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldursw_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.Sturb in
theorem gb10_sturb_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4640, 4641, 4642] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atMemory (base + offset x) (dbytes (dsz x)) (storeAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.sturb_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.Sturh in
theorem gb10_sturh_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4643, 4644, 4645] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atMemory (base + offset x) (dbytes (dsz x)) (storeAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.sturh_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.Stur in
theorem gb10_stur_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4637, 4638, 4639] s
      let atBase := loadBaseState 4614 4615 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.stur_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

end IsaWitness.Chip.GB10
end
