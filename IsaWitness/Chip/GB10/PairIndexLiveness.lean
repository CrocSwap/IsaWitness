/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open Forms.LoadStore.LdpPost in
/-- GB10 post-indexed LDP executes the checked RAM transfers and actual exception paths. -/
theorem gb10_ldpPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairReadReleaseBacking atRead base (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let early := indexedEodState 1208 (ovWB x) before
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) before
  have cutRegs := pairIndexLoadEntry_regs (ovWB x) (ovLDP x) before
  have earlyRegs := indexedEodState_regs 1208 (ovWB x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  refine ldpPost_noME x s ready off lse
    (pairStackEntry_of_matches s cut x.Rn cutRegs ready off encoding matched) ?_
    (indexedTakenBti_of_matches [] s early earlyRegs ready off encoding matched)
    (indexedTakenBti_of_matches [] s cut cutRegs ready off encoding matched)
  dsimp only
  intro ordinary
  unfold PairIndexLoadReady
  dsimp only
  intro spOK
  let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
  obtain ⟨user, halted, quiet, latch, profile⟩ :=
    decodedLoadEntryInputs [] s atRead regs ready off encoding matched
  have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
  exact pairReadNormalOrFault (scope ordinary spOK) data gpr rfl
    (by unfold dsz; split <;> decide) user halted quiet latch profile

open Forms.LoadStore.StpPre in
/-- GB10 pre-indexed STP uses the checked RAM chunks after the actual source draws. -/
theorem gb10_stpPre_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairStoreReleaseScope atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) before
  have cutRegs := indexedEodState_regs 1209 (ovST x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  refine stpPre_noME x s ready off lse
    (pairStackEntry_of_matches s cut x.Rn cutRegs ready off encoding matched) ?_
    (indexedTakenBti_of_matches [] s cut cutRegs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  unfold PairIndexStoreReady
  dsimp only
  intro spOK value
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead)
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = before.regs :=
    (frame_bigEndState sampled).1.trans
      ((pairStoreDataState_regs x.Rn x.Rt x.Rt2 rtU baseRead).trans ((pairTransfer_regs cut x.Rn).trans cutRegs))
  obtain ⟨user, halted, quiet, latch, profile⟩ :=
    decodedLoadEntryInputs [] s atWrite regs ready off encoding matched
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact pairStoreNormalOrFault (scope rtU ordinary spOK) acc gpr value
    (by unfold dsz; split <;> decide) user halted quiet latch profile
open Forms.LoadStore.LdpPre in
/-- GB10 pre-indexed LDP executes the checked RAM transfers and actual exception paths. -/
theorem gb10_ldpPre_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairReadReleaseBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let early := indexedEodState 1208 (ovWB x) before
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) before
  have cutRegs := pairIndexLoadEntry_regs (ovWB x) (ovLDP x) before
  have earlyRegs := indexedEodState_regs 1208 (ovWB x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  refine ldpPre_noME x s ready off lse
    (pairStackEntry_of_matches s cut x.Rn cutRegs ready off encoding matched) ?_
    (indexedTakenBti_of_matches [] s early earlyRegs ready off encoding matched)
    (indexedTakenBti_of_matches [] s cut cutRegs ready off encoding matched)
  dsimp only
  intro ordinary
  unfold PairIndexLoadReady
  dsimp only
  intro spOK
  let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
  obtain ⟨user, halted, quiet, latch, profile⟩ :=
    decodedLoadEntryInputs [] s atRead regs ready off encoding matched
  have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
  exact pairReadNormalOrFault (scope ordinary spOK) data gpr rfl
    (by unfold dsz; split <;> decide) user halted quiet latch profile

open Forms.LoadStore.StpPost in
/-- GB10 post-indexed STP uses the checked RAM chunks after the actual source draws. -/
theorem gb10_stpPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairStoreReleaseScope atWrite base (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) before
  have cutRegs := indexedEodState_regs 1209 (ovST x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  refine stpPost_noME x s ready off lse
    (pairStackEntry_of_matches s cut x.Rn cutRegs ready off encoding matched) ?_
    (indexedTakenBti_of_matches [] s cut cutRegs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  unfold PairIndexStoreReady
  dsimp only
  intro spOK value
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead)
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = before.regs :=
    (frame_bigEndState sampled).1.trans
      ((pairStoreDataState_regs x.Rn x.Rt x.Rt2 rtU baseRead).trans ((pairTransfer_regs cut x.Rn).trans cutRegs))
  obtain ⟨user, halted, quiet, latch, profile⟩ :=
    decodedLoadEntryInputs [] s atWrite regs ready off encoding matched
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact pairStoreNormalOrFault (scope rtU ordinary spOK) acc gpr value
    (by unfold dsz; split <;> decide) user halted quiet latch profile

end IsaWitness.Chip.GB10
end
