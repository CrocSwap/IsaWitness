/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
public import IsaWitness.Chip.GB10.GprStoreLiveness

import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.RegisterOffsetNoME
public import IsaWitness.Chip.GB10.ScalarMemoryBranchScope
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBranchBtt

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.AddSubExtend (extendSites kind)
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open Forms.LoadStore.LdrReg in
theorem gb10_ldrReg_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrReg_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrbReg in
theorem gb10_ldrbReg_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrbReg_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrhReg in
theorem gb10_ldrhReg_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrhReg_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrsbReg in
theorem gb10_ldrsbReg_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrsbReg_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrshReg in
theorem gb10_ldrshReg_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrshReg_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.LdrswReg in
theorem gb10_ldrswReg_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldrswReg_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrReg in
theorem gb10_strReg_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strReg_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrbReg in
theorem gb10_strbReg_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strbReg_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

open Forms.LoadStore.StrhReg in
theorem gb10_strhReg_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.strhReg_branch_btt gb10ScalarMemoryBranchScope x s ready step encoding matched scope

end IsaWitness.Chip.GB10
end
