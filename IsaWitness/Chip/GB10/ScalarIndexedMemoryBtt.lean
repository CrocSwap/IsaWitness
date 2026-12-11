/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Chip.GB10.ScalarIndexLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexedMemoryBtt
public import IsaWitness.Chip.GB10.GprStoreLiveness

import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Chip.GB10.IndexedMemoryBranchScope
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexedBranchBtt

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Mem.Store IsaWitness.Std.Exception
open IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open Forms.LoadStore.LdrImmPost in
theorem gb10_ldrPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrPost_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrImmPre in
theorem gb10_ldrPre_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrPre_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrbImmPost in
theorem gb10_ldrbPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrbPost_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrbImmPre in
theorem gb10_ldrbPre_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrbPre_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrImmPost in
theorem gb10_strPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite base (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strPost_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrImmPre in
theorem gb10_strPre_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strPre_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrbImmPost in
theorem gb10_strbPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite base (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strbPost_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrbImmPre in
theorem gb10_strbPre_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strbPre_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrhImmPost in
theorem gb10_ldrhPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrhPost_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrhImmPre in
theorem gb10_ldrhPre_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrhPre_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrsbImmPost in
theorem gb10_ldrsbPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrsbPost_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrsbImmPre in
theorem gb10_ldrsbPre_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrsbPre_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrshImmPost in
theorem gb10_ldrshPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrshPost_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrswImmPost in
theorem gb10_ldrswPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrswPost_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrswImmPre in
theorem gb10_ldrswPre_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrswPre_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrhImmPost in
theorem gb10_strhPost_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite base (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strhPost_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrhImmPre in
theorem gb10_strhPre_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strhPre_branch_btt gb10IndexedMemoryBranchScope x s ready step encoding matched scope

end IsaWitness.Chip.GB10
end
