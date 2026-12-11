/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarOffsetNoME

import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open Forms.LoadStore.LdrbImmU in
/-- The GB10 unsigned-immediate LDRB uses its checked RAM and exception paths. -/
theorem gb10_ldrbImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4480, 4481, 4482] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrbImmU_noME x s ready off
    (loadStackEntry_of_matches [4480, 4481, 4482] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4480, 4481, 4482] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4480, 4481, 4482] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrsbImmU in
/-- The GB10 unsigned-immediate LDRSB uses its checked RAM and exception paths. -/
theorem gb10_ldrsbImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4498, 4499, 4500] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrsbImmU_noME x s ready off
    (loadStackEntry_of_matches [4498, 4499, 4500] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4498, 4499, 4500] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4498, 4499, 4500] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrshImmU in
/-- The GB10 unsigned-immediate LDRSH uses its checked RAM and exception paths. -/
theorem gb10_ldrshImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4507, 4508, 4509] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrshImmU_noME x s ready off
    (loadStackEntry_of_matches [4507, 4508, 4509] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4507, 4508, 4509] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4507, 4508, 4509] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrswImmU in
/-- The GB10 unsigned-immediate LDRSW uses its checked RAM and exception paths. -/
theorem gb10_ldrswImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4516, 4517, 4518] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrswImmU_noME x s ready off
    (loadStackEntry_of_matches [4516, 4517, 4518] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4516, 4517, 4518] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4516, 4517, 4518] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.StrbImmU in
/-- The GB10 unsigned-immediate STRB uses its checked RAM and exception paths. -/
theorem gb10_strbImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4534, 4535, 4536] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atMemory (base + offset x) (dbytes (dsz x)) (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine strbImmU_noME x s ready off
    (loadStackEntry_of_matches [4534, 4535, 4536] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4534, 4535, 4536] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedStore_of_matches [4534, 4535, 4536] s 4463 4464 (x.Rn.toNat != 31) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.StrhImmU in
/-- The GB10 unsigned-immediate STRH uses its checked RAM and exception paths. -/
theorem gb10_strhImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4543, 4544, 4545] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atMemory (base + offset x) (dbytes (dsz x)) (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine strhImmU_noME x s ready off
    (loadStackEntry_of_matches [4543, 4544, 4545] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4543, 4544, 4545] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedStore_of_matches [4543, 4544, 4545] s 4463 4464 (x.Rn.toNat != 31) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.Ldurb in
/-- The GB10 signed-offset unscaled LDURB uses its checked RAM and exception paths. -/
theorem gb10_ldurb_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4619, 4620, 4621] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldurb_noME x s ready off
    (loadStackEntry_of_matches [4619, 4620, 4621] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4619, 4620, 4621] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4619, 4620, 4621] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.Ldurh in
/-- The GB10 signed-offset unscaled LDURH uses its checked RAM and exception paths. -/
theorem gb10_ldurh_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4622, 4623, 4624] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldurh_noME x s ready off
    (loadStackEntry_of_matches [4622, 4623, 4624] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4622, 4623, 4624] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4622, 4623, 4624] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.Ldursh in
/-- The GB10 signed-offset unscaled LDURSH uses its checked RAM and exception paths. -/
theorem gb10_ldursh_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4628, 4629, 4630] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldursh_noME x s ready off
    (loadStackEntry_of_matches [4628, 4629, 4630] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4628, 4629, 4630] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4628, 4629, 4630] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.Ldursw in
/-- The GB10 signed-offset unscaled LDURSW uses its checked RAM and exception paths. -/
theorem gb10_ldursw_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4631, 4632, 4633] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atMemory (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldursw_noME x s ready off
    (loadStackEntry_of_matches [4631, 4632, 4633] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4631, 4632, 4633] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4631, 4632, 4633] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.Sturb in
/-- The GB10 signed-offset unscaled STURB uses its checked RAM and exception paths. -/
theorem gb10_sturb_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4640, 4641, 4642] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atMemory (base + offset x) (dbytes (dsz x)) (storeAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine sturb_noME x s ready off
    (loadStackEntry_of_matches [4640, 4641, 4642] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4640, 4641, 4642] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedStore_of_matches [4640, 4641, 4642] s 4614 4615 (tc x) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.Sturh in
/-- The GB10 signed-offset unscaled STURH uses its checked RAM and exception paths. -/
theorem gb10_sturh_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4643, 4644, 4645] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atMemory (base + offset x) (dbytes (dsz x)) (storeAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine sturh_noME x s ready off
    (loadStackEntry_of_matches [4643, 4644, 4645] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4643, 4644, 4645] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedStore_of_matches [4643, 4644, 4645] s 4614 4615 (tc x) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

end IsaWitness.Chip.GB10
end
