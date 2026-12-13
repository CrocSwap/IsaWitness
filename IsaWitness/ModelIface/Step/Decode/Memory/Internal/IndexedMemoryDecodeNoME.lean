/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Defs.IndexedMemoryBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Mem.Store IsaWitness.Std.Exception
open IsaWitness.Std.Regime
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}

open Forms.LoadStore.LdrImmPost in
private theorem ldrPost_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
  refine ldrPost_noME x s ready off
    (configuration.stackEntry [4465, 4466,
                               4467] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4465, 4466, 4467] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4465, 4466, 4467] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.LdrImmPre in
private theorem ldrPre_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
  refine ldrPre_noME x s ready off
    (configuration.stackEntry [4468, 4469,
                               4470] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4468, 4469, 4470] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4468, 4469, 4470] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.LdrbImmPost in
private theorem ldrbPost_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
  refine ldrbPost_noME x s ready off
    (configuration.stackEntry [4474, 4475,
                               4476] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4474, 4475, 4476] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4474, 4475, 4476] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.LdrbImmPre in
private theorem ldrbPre_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
  refine ldrbPre_noME x s ready off
    (configuration.stackEntry [4477, 4478,
                               4479] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4477, 4478, 4479] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4477, 4478, 4479] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.StrImmPost in
private theorem strPost_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite base (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
  refine strPost_noME x s ready off
    (configuration.stackEntry [4519, 4520,
                               4521] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4519, 4520, 4521] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4519, 4520, 4521] s cut 4463 4464 true true rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)

open Forms.LoadStore.StrImmPre in
private theorem strPre_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
  refine strPre_noME x s ready off
    (configuration.stackEntry [4522, 4523,
                               4524] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4522, 4523, 4524] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4522, 4523, 4524] s cut 4463 4464 true false rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)

open Forms.LoadStore.StrbImmPost in
private theorem strbPost_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite base (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
  refine strbPost_noME x s ready off
    (configuration.stackEntry [4528, 4529,
                               4530] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4528, 4529, 4530] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4528, 4529, 4530] s cut 4463 4464 true true rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)

open Forms.LoadStore.StrbImmPre in
private theorem strbPre_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
  refine strbPre_noME x s ready off
    (configuration.stackEntry [4531, 4532,
                               4533] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4531, 4532, 4533] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4531, 4532, 4533] s cut 4463 4464 true false rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)

open Forms.LoadStore.LdrhImmPost in
private theorem ldrhPost_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
  refine ldrhPost_noME x s ready off
    (configuration.stackEntry [4483, 4484,
                               4485] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4483, 4484, 4485] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4483, 4484, 4485] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.LdrhImmPre in
private theorem ldrhPre_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
  refine ldrhPre_noME x s ready off
    (configuration.stackEntry [4486, 4487,
                               4488] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4486, 4487, 4488] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4486, 4487, 4488] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.LdrsbImmPost in
private theorem ldrsbPost_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
  refine ldrsbPost_noME x s ready off
    (configuration.stackEntry [4492, 4493,
                               4494] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4492, 4493, 4494] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4492, 4493, 4494] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.LdrsbImmPre in
private theorem ldrsbPre_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
  refine ldrsbPre_noME x s ready off
    (configuration.stackEntry [4495, 4496,
                               4497] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4495, 4496, 4497] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4495, 4496, 4497] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.LdrshImmPost in
private theorem ldrshPost_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
  refine ldrshPost_noME x s ready off
    (configuration.stackEntry [4501, 4502,
                               4503] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4501, 4502, 4503] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4501, 4502, 4503] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.LdrswImmPost in
private theorem ldrswPost_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
  refine ldrswPost_noME x s ready off
    (configuration.stackEntry [4510, 4511,
                               4512] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4510, 4511, 4512] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4510, 4511, 4512] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.LdrswImmPre in
private theorem ldrswPre_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
  refine ldrswPre_noME x s ready off
    (configuration.stackEntry [4513, 4514,
                               4515] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4513, 4514, 4515] s cut regs ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4513, 4514, 4515] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope ordinary)


open Forms.LoadStore.StrhImmPost in
private theorem strhPost_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite base (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
  refine strhPost_noME x s ready off
    (configuration.stackEntry [4537, 4538,
                               4539] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4537, 4538, 4539] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4537, 4538, 4539] s cut 4463 4464 true true rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)

open Forms.LoadStore.StrhImmPre in
private theorem strhPre_branch_noME {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 true cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
  refine strhPre_noME x s ready off
    (configuration.stackEntry [4540, 4541,
                               4542] s cut 4463 4464 x.Rn regs ready off encoding matched)
    ?_ (configuration.takenBti [4540, 4541, 4542] s cut regs ready off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4540, 4541, 4542] s cut 4463 4464 true false rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready off encoding matched (scope rtU ordinary)

theorem indexedMemoryForms_noModelError
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking) :
    ∀ row ∈ indexedMemoryBranchForms configuration, row.NoModelError := by
  unfold indexedMemoryBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrbPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrbPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strbPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strbPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrhPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrhPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrsbPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrsbPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrshPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrswPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrswPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strhPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strhPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
