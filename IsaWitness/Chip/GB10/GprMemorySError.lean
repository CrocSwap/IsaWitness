/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprLoadLiveness
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.NoSErrorMemory

import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit IsaWitness.Std.Exception
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std (State)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open Forms.LoadStore.LdrImmU in
theorem gb10_ldrImmU_noSError {real : Type} [SailReal real]
    (x : Fields) (s : IsaWitness.Std.State) (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let decoded := ldrDecodeState s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrImmU_noSError x s ready off nonReset
    (loadStackEntry_of_matches [4471, 4472, 4473] s 4463 4464 x.Rn ready off encoding matched)
    ?_
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4471, 4472, 4473] s 4463 4464 (x.Rn.toNat != 31) x.Rn
      (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; split <;> decide)
      ready off encoding matched (backing ordinary)

open Forms.LoadStore.LdrhImmU in
/-- A GB10 unsigned-immediate halfword load reaches a normal return or an architectural
exception using the actually translated RAM and the model's three routed exception actions. -/
theorem gb10_ldrhImmU_noSError {real : Type} [SailReal real]
    (x : Fields) (s : IsaWitness.Std.State) (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let decoded := loadDecodeState form [4489, 4490, 4491] s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrhImmU_noSError x s ready off nonReset
    (loadStackEntry_of_matches [4489, 4490, 4491] s 4463 4464 x.Rn ready off encoding matched)
    ?_
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4489, 4490, 4491] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (backing ordinary)

open Forms.LoadStore.Ldur in
theorem gb10_ldur_noSError {real : Type} [SailReal real]
    (x : Fields) (s : IsaWitness.Std.State) (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let decoded := loadDecodeState form [4616, 4617, 4618] s
      let atBase := loadBaseState 4614 4615 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldur_noSError x s ready off nonReset
    (loadStackEntry_of_matches [4616, 4617, 4618] s 4614 4615 x.Rn ready off encoding matched)
    ?_
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4616, 4617, 4618] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; split <;> decide)
    ready off encoding matched (backing ordinary)

open Forms.LoadStore.StrImmU in
theorem gb10_strImmU_noSError {real : Type} [SailReal real]
    (x : Fields) (s : IsaWitness.Std.State) (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4525, 4526, 4527] s
      let atBase := loadBaseState 4463 4464 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine strImmU_noSError x s ready off nonReset
    (loadStackEntry_of_matches [4525, 4526, 4527] s 4463 4464 x.Rn ready off encoding matched)
    ?_
  dsimp only
  intro ordinary
  exact backedStore_of_matches [4525, 4526, 4527] s 4463 4464 (x.Rn.toNat != 31) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; split <;> decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.Stur in
theorem gb10_stur_noSError {real : Type} [SailReal real]
    (x : Fields) (s : IsaWitness.Std.State) (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4637, 4638, 4639] s
      let atBase := loadBaseState 4614 4615 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) decoded)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine stur_noSError x s ready off nonReset
    (loadStackEntry_of_matches [4637, 4638, 4639] s 4614 4615 x.Rn ready off encoding matched)
    ?_
  dsimp only
  intro ordinary
  exact backedStore_of_matches [4637, 4638, 4639] s 4614 4615 (tc x) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; split <;> decide) ready off encoding matched (scope ordinary)

end IsaWitness.Chip.GB10
end
