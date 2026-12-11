/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexNoME
public import IsaWitness.Chip.GB10.GprStoreLiveness

import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Mem.Store IsaWitness.Std.Exception
open IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem indexedBaseRead_regs (first second : Nat) (rn : BitVec 5) (cut : State) :
    (if rn.toNat = 31 then spCheckState (loadBaseState first second cut) else loadBaseState first second cut).regs =
      cut.regs := by
  split
  · simp only [spCheckState, skipState_regs, bump_regs, loadBaseState_regs]
  · exact loadBaseState_regs first second cut

private theorem indexedStackEntry_of_matches {form : Form} (sites : List Nat) (s cut : State)
    (first second : Nat) (rn : BitVec 5) (regs : cut.regs = (loadDecodeState form sites s).regs)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    LoadStackEntry rn (loadBaseState first second cut) := by
  intro _ _
  let checked := spCheckState (loadBaseState first second cut)
  have same : checked.regs = cut.regs := by
    simp only [checked, spCheckState, skipState_regs, bump_regs, loadBaseState_regs]
  obtain ⟨user, halted, quiet, _, profile⟩ :=
    decodedLoadEntryInputs sites s checked (same.trans regs) ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile

private theorem indexedTakenBti_of_matches {form : Form} (sites : List Nat) (s cut : State)
    (regs : cut.regs = (loadDecodeState form sites s).regs)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    TakenBtiEdge cut := by
  apply (takenBtiEdge_iff cut).2
  intro _ _
  obtain ⟨user, halted, quiet, latch, profile⟩ :=
    decodedLoadEntryInputs sites s cut regs ready off encoding matched
  obtain ⟨final, taken⟩ := gb10_branchTargetException_taken (pcBits cut) cut user halted quiet latch profile
  exact ⟨_, final, taken, rfl⟩

private theorem backedIndexedLoad_of_matches {form : Form} (sites : List Nat) (s cut : State)
    (first second : Nat) (tag post : Bool) (rn : BitVec 5) (n : Nat) (offset : BitVec 64)
    (regs : cut.regs = (loadDecodeState form sites s).regs) (positive : 0 < n)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (scope : let atBase := loadBaseState first second cut
      let atRead := if rn.toNat = 31 then spCheckState atBase else atBase
      let base := if rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 rn atRead.regs
      (rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (if post then base else base + offset) n (loadAccess first second tag cut)) :
    IndexedLoadReadReady rn n offset post (loadBaseState first second cut) (loadAccess first second tag cut) := by
  unfold IndexedLoadReadReady
  dsimp only
  intro stackOK
  let atRead := if rn.toNat = 31 then spCheckState (loadBaseState first second cut)
    else loadBaseState first second cut
  have same := (indexedBaseRead_regs first second rn cut).trans regs
  obtain ⟨user, halted, quiet, latch, profile⟩ :=
    decodedLoadEntryInputs sites s atRead same ready off encoding matched
  obtain ⟨c, path, lanes, memory, little, whole, bytes⟩ := scope stackOK
  have gpr : (loadAccess first second tag cut).acctype = .AccessType_GPR := rfl
  exact ⟨c, plainGprReadReady_of_releaseBacking positive path lanes memory little gpr
    user halted quiet latch profile whole bytes⟩

private theorem backedIndexedStore_of_matches {form : Form} (sites : List Nat) (s cut : State)
    (first second : Nat) (tag post rtU : Bool) (rn : BitVec 5) (n : Nat) (offset : BitVec 64)
    (regs : cut.regs = (loadDecodeState form sites s).regs)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (scope : let atBase := loadBaseState first second cut
      let baseRead := if rn.toNat = 31 then spCheckState atBase else atBase
      let base := if rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (if post then base else base + offset) n (storeAccess first second tag cut)) :
    IndexedStoreWriteReady rn n offset post rtU (loadBaseState first second cut) (storeAccess first second tag cut) := by
  unfold IndexedStoreWriteReady
  dsimp only
  intro stackOK value
  let baseRead := if rn.toNat = 31 then spCheckState (loadBaseState first second cut)
    else loadBaseState first second cut
  let atWrite := if rtU then bumpState 6 baseRead else baseRead
  have writeRegs : atWrite.regs = baseRead.regs := by dsimp only [atWrite]; split <;> rfl
  have same := writeRegs.trans ((indexedBaseRead_regs first second rn cut).trans regs)
  obtain ⟨user, halted, quiet, latch, profile⟩ :=
    decodedLoadEntryInputs sites s atWrite same ready off encoding matched
  have gpr : (storeAccess first second tag cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (storeAccess first second tag cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact storeNormalOrFault (scope stackOK) acc gpr value width user halted quiet latch profile

open Forms.LoadStore.LdrImmPost in
/-- The GB10 post-indexed LDR uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
  refine ldrPost_noME x s ready off
    (indexedStackEntry_of_matches [4465, 4466, 4467] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4465, 4466, 4467] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4465, 4466, 4467] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrImmPre in
/-- The GB10 pre-indexed LDR uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrPre_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
  refine ldrPre_noME x s ready off
    (indexedStackEntry_of_matches [4468, 4469, 4470] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4468, 4469, 4470] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4468, 4469, 4470] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrbImmPost in
/-- The GB10 post-indexed LDRB uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrbPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
  refine ldrbPost_noME x s ready off
    (indexedStackEntry_of_matches [4474, 4475, 4476] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4474, 4475, 4476] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4474, 4475, 4476] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrbImmPre in
/-- The GB10 pre-indexed LDRB uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrbPre_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
  refine ldrbPre_noME x s ready off
    (indexedStackEntry_of_matches [4477, 4478, 4479] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4477, 4478, 4479] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4477, 4478, 4479] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.StrImmPost in
/-- The GB10 post-indexed STR uses actual RAM and exceptions before writing back its base. -/
theorem gb10_strPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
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
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
  refine strPost_noME x s ready off
    (indexedStackEntry_of_matches [4519, 4520, 4521] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4519, 4520, 4521] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact backedIndexedStore_of_matches [4519, 4520, 4521] s cut 4463 4464 true true rtU x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)
open Forms.LoadStore.StrImmPre in
/-- The GB10 pre-indexed STR uses actual RAM and exceptions before writing back its base. -/
theorem gb10_strPre_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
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
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
  refine strPre_noME x s ready off
    (indexedStackEntry_of_matches [4522, 4523, 4524] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4522, 4523, 4524] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact backedIndexedStore_of_matches [4522, 4523, 4524] s cut 4463 4464 true false rtU x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)
open Forms.LoadStore.StrbImmPost in
/-- The GB10 post-indexed STRB uses actual RAM and exceptions before writing back its base. -/
theorem gb10_strbPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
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
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
  refine strbPost_noME x s ready off
    (indexedStackEntry_of_matches [4528, 4529, 4530] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4528, 4529, 4530] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact backedIndexedStore_of_matches [4528, 4529, 4530] s cut 4463 4464 true true rtU x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)
open Forms.LoadStore.StrbImmPre in
/-- The GB10 pre-indexed STRB uses actual RAM and exceptions before writing back its base. -/
theorem gb10_strbPre_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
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
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
  refine strbPre_noME x s ready off
    (indexedStackEntry_of_matches [4531, 4532, 4533] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4531, 4532, 4533] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact backedIndexedStore_of_matches [4531, 4532, 4533] s cut 4463 4464 true false rtU x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)
open Forms.LoadStore.LdrhImmPost in
/-- The GB10 post-indexed LDRH uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrhPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
  refine ldrhPost_noME x s ready off
    (indexedStackEntry_of_matches [4483, 4484, 4485] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4483, 4484, 4485] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4483, 4484, 4485] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrhImmPre in
/-- The GB10 pre-indexed LDRH uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrhPre_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
  refine ldrhPre_noME x s ready off
    (indexedStackEntry_of_matches [4486, 4487, 4488] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4486, 4487, 4488] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4486, 4487, 4488] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrsbImmPost in
/-- The GB10 post-indexed LDRSB uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrsbPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
  refine ldrsbPost_noME x s ready off
    (indexedStackEntry_of_matches [4492, 4493, 4494] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4492, 4493, 4494] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4492, 4493, 4494] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrsbImmPre in
/-- The GB10 pre-indexed LDRSB uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrsbPre_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
  refine ldrsbPre_noME x s ready off
    (indexedStackEntry_of_matches [4495, 4496, 4497] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4495, 4496, 4497] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4495, 4496, 4497] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrshImmPost in
/-- The GB10 post-indexed LDRSH uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrshPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
  refine ldrshPost_noME x s ready off
    (indexedStackEntry_of_matches [4501, 4502, 4503] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4501, 4502, 4503] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4501, 4502, 4503] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrswImmPost in
/-- The GB10 post-indexed LDRSW uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrswPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
  refine ldrswPost_noME x s ready off
    (indexedStackEntry_of_matches [4510, 4511, 4512] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4510, 4511, 4512] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4510, 4511, 4512] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.LdrswImmPre in
/-- The GB10 pre-indexed LDRSW uses the actual memory and overlap paths before writeback. -/
theorem gb10_ldrswPre_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
  refine ldrswPre_noME x s ready off
    (indexedStackEntry_of_matches [4513, 4514, 4515] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4513, 4514, 4515] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedIndexedLoad_of_matches [4513, 4514, 4515] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)

open Forms.LoadStore.StrhImmPost in
/-- The GB10 post-indexed STRH uses actual RAM and exceptions before writing back its base. -/
theorem gb10_strhPost_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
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
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
  refine strhPost_noME x s ready off
    (indexedStackEntry_of_matches [4537, 4538, 4539] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4537, 4538, 4539] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact backedIndexedStore_of_matches [4537, 4538, 4539] s cut 4463 4464 true true rtU x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)
open Forms.LoadStore.StrhImmPre in
/-- The GB10 pre-indexed STRH uses actual RAM and exceptions before writing back its base. -/
theorem gb10_strhPre_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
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
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
  refine strhPre_noME x s ready off
    (indexedStackEntry_of_matches [4540, 4541, 4542] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (indexedTakenBti_of_matches [4540, 4541, 4542] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact backedIndexedStore_of_matches [4540, 4541, 4542] s cut 4463 4464 true false rtU x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)

end IsaWitness.Chip.GB10
end
