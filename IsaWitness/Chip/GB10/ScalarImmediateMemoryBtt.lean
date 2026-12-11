/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt

import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
public import IsaWitness.Chip.GB10.ScalarMemoryBranchScope
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarImmediateBranchBtt

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open Forms.LoadStore.LdrhImmU in
theorem gb10_ldrhImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let decoded := loadDecodeState form [4489, 4490, 4491] s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrhImmU_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched backing

open Forms.LoadStore.LdrImmU in
theorem gb10_ldrImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let decoded := ldrDecodeState s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrImmU_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched backing

open Forms.LoadStore.LdrbImmU in
theorem gb10_ldrbImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4480, 4481, 4482] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrbImmU_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrsbImmU in
theorem gb10_ldrsbImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4498, 4499, 4500] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrsbImmU_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrshImmU in
theorem gb10_ldrshImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4507, 4508, 4509] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrshImmU_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrswImmU in
theorem gb10_ldrswImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4516, 4517, 4518] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrswImmU_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrbImmU in
theorem gb10_strbImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4534, 4535, 4536] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atMemory (base + offset x) (dbytes (dsz x)) (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strbImmU_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrhImmU in
theorem gb10_strhImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4543, 4544, 4545] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atMemory (base + offset x) (dbytes (dsz x)) (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strhImmU_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrImmU in
theorem gb10_strImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4525, 4526, 4527] s
      let atBase := loadBaseState 4463 4464 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strImmU_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

end IsaWitness.Chip.GB10
end
