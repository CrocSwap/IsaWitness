/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexedMemoryBtt

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexNoME
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
public import IsaWitness.ModelIface.Step.Decode.Memory.Defs.IndexedMemoryBranchScope
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Mem.Store IsaWitness.Std.Exception
open IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}

open Forms.LoadStore.LdrImmPost in
theorem ldrPost_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
  refine ldrPost_btt x s ready step
    (configuration.stackEntry [4465, 4466,
                               4467] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4465, 4466, 4467] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4465, 4466, 4467] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.LdrImmPre in
theorem ldrPre_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
  refine ldrPre_btt x s ready step
    (configuration.stackEntry [4468, 4469,
                               4470] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4468, 4469, 4470] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4468, 4469, 4470] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.LdrbImmPost in
theorem ldrbPost_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
  refine ldrbPost_btt x s ready step
    (configuration.stackEntry [4474, 4475,
                               4476] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4474, 4475, 4476] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4474, 4475, 4476] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.LdrbImmPre in
theorem ldrbPre_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
  refine ldrbPre_btt x s ready step
    (configuration.stackEntry [4477, 4478,
                               4479] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4477, 4478, 4479] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4477, 4478, 4479] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.StrImmPost in
theorem strPost_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
  refine strPost_btt x s ready step
    (configuration.stackEntry [4519, 4520,
                               4521] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4519, 4520, 4521] s cut regs ready step.off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4519, 4520, 4521] s cut 4463 4464 true true rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope rtU ordinary)

open Forms.LoadStore.StrImmPre in
theorem strPre_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
  refine strPre_btt x s ready step
    (configuration.stackEntry [4522, 4523,
                               4524] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4522, 4523, 4524] s cut regs ready step.off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4522, 4523, 4524] s cut 4463 4464 true false rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope rtU ordinary)

open Forms.LoadStore.StrbImmPost in
theorem strbPost_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
  refine strbPost_btt x s ready step
    (configuration.stackEntry [4528, 4529,
                               4530] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4528, 4529, 4530] s cut regs ready step.off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4528, 4529, 4530] s cut 4463 4464 true true rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope rtU ordinary)

open Forms.LoadStore.StrbImmPre in
theorem strbPre_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
  refine strbPre_btt x s ready step
    (configuration.stackEntry [4531, 4532,
                               4533] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4531, 4532, 4533] s cut regs ready step.off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4531, 4532, 4533] s cut 4463 4464 true false rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope rtU ordinary)

open Forms.LoadStore.LdrhImmPost in
theorem ldrhPost_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
  refine ldrhPost_btt x s ready step
    (configuration.stackEntry [4483, 4484,
                               4485] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4483, 4484, 4485] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4483, 4484, 4485] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.LdrhImmPre in
theorem ldrhPre_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
  refine ldrhPre_btt x s ready step
    (configuration.stackEntry [4486, 4487,
                               4488] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4486, 4487, 4488] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4486, 4487, 4488] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.LdrsbImmPost in
theorem ldrsbPost_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
  refine ldrsbPost_btt x s ready step
    (configuration.stackEntry [4492, 4493,
                               4494] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4492, 4493, 4494] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4492, 4493, 4494] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.LdrsbImmPre in
theorem ldrsbPre_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
  refine ldrsbPre_btt x s ready step
    (configuration.stackEntry [4495, 4496,
                               4497] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4495, 4496, 4497] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4495, 4496, 4497] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.LdrshImmPost in
theorem ldrshPost_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
  refine ldrshPost_btt x s ready step
    (configuration.stackEntry [4501, 4502,
                               4503] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4501, 4502, 4503] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4501, 4502, 4503] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.LdrswImmPost in
theorem ldrswPost_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
  refine ldrswPost_btt x s ready step
    (configuration.stackEntry [4510, 4511,
                               4512] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4510, 4511, 4512] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4510, 4511, 4512] s cut 4463 4464 true true x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.LdrswImmPre in
theorem ldrswPre_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 true cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
  have regs := indexedEodState_regs 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
  refine ldrswPre_btt x s ready step
    (configuration.stackEntry [4513, 4514,
                               4515] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4513, 4514, 4515] s cut regs ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4513, 4514, 4515] s cut 4463 4464 true false x.Rn (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.StrhImmPost in
theorem strhPost_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
  refine strhPost_btt x s ready step
    (configuration.stackEntry [4537, 4538,
                               4539] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4537, 4538, 4539] s cut regs ready step.off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4537, 4538, 4539] s cut 4463 4464 true true rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope rtU ordinary)

open Forms.LoadStore.StrhImmPre in
theorem strhPre_branch_btt {real : Type} [SailReal real]
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
  have regs := indexedEodState_regs 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
  refine strhPre_btt x s ready step
    (configuration.stackEntry [4540, 4541,
                               4542] s cut 4463 4464 x.Rn regs ready step.off encoding matched)
    ?_ (configuration.takenBti [4540, 4541, 4542] s cut regs ready step.off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4540, 4541, 4542] s cut 4463 4464 true false rtU x.Rn
      (dbytes (dsz x))
    (offset x) regs (by unfold dbytes dsz; first | decide | split <;> decide)
    ready step.off encoding matched (scope rtU ordinary)

end IsaWitness.Std.UserView.Decode
end
