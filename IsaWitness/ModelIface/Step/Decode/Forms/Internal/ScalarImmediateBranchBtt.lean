/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Defs.ScalarMemoryBranchScope
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}

open Forms.LoadStore.LdrhImmU in
theorem ldrhImmU_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : let decoded := loadDecodeState form [4489, 4490, 4491] s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrhImmU_btt x s ready step
    (configuration.stackEntry [4489, 4490, 4491] s 4463 4464 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4489, 4490, 4491] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4489, 4490, 4491] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched
        (backing ordinary)


open Forms.LoadStore.LdrImmU in
theorem ldrImmU_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : let decoded := ldrDecodeState s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrImmU_btt x s ready step
    (configuration.stackEntry [4471, 4472, 4473] s 4463 4464 x.Rn ready step.off encoding matched)
    ?_ ?_
  · dsimp only
    intro ordinary
    exact configuration.loadRead [4471, 4472, 4473] s 4463 4464 (x.Rn.toNat != 31) x.Rn
      (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; split <;> decide)
      ready step.off encoding matched (backing ordinary)
  · dsimp only
    intro _ _
    exact configuration.branchTargetTaken [4471, 4472, 4473] s ready step.off encoding matched


open Forms.LoadStore.LdrbImmU in
theorem ldrbImmU_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4480, 4481, 4482] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrbImmU_btt x s ready step
    (configuration.stackEntry [4480, 4481, 4482] s 4463 4464 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4480, 4481, 4482] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4480, 4481, 4482] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched
        (scope ordinary)


open Forms.LoadStore.LdrsbImmU in
theorem ldrsbImmU_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4498, 4499, 4500] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrsbImmU_btt x s ready step
    (configuration.stackEntry [4498, 4499, 4500] s 4463 4464 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4498, 4499, 4500] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4498, 4499, 4500] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched
        (scope ordinary)


open Forms.LoadStore.LdrshImmU in
theorem ldrshImmU_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4507, 4508, 4509] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrshImmU_btt x s ready step
    (configuration.stackEntry [4507, 4508, 4509] s 4463 4464 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4507, 4508, 4509] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4507, 4508, 4509] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched
        (scope ordinary)


open Forms.LoadStore.LdrswImmU in
theorem ldrswImmU_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4516, 4517, 4518] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrswImmU_btt x s ready step
    (configuration.stackEntry [4516, 4517, 4518] s 4463 4464 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4516, 4517, 4518] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4516, 4517, 4518] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched
        (scope ordinary)


open Forms.LoadStore.StrbImmU in
theorem strbImmU_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4534, 4535, 4536] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + offset x) (dbytes (dsz x))
            (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine strbImmU_btt x s ready step
    (configuration.stackEntry [4534, 4535, 4536] s 4463 4464 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4534, 4535, 4536] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4534, 4535, 4536] s 4463 4464 (x.Rn.toNat != 31) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.StrhImmU in
theorem strhImmU_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4543, 4544, 4545] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + offset x) (dbytes (dsz x))
            (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine strhImmU_btt x s ready step
    (configuration.stackEntry [4543, 4544, 4545] s 4463 4464 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4543, 4544, 4545] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4543, 4544, 4545] s 4463 4464 (x.Rn.toNat != 31) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.StrImmU in
theorem strImmU_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4525, 4526, 4527] s
      let atBase := loadBaseState 4463 4464 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine strImmU_btt x s ready step
    (configuration.stackEntry [4525, 4526, 4527] s 4463 4464 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4525, 4526, 4527] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4525, 4526, 4527] s 4463 4464 (x.Rn.toNat != 31) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; split <;> decide) ready step.off encoding matched
        (scope ordinary)


end IsaWitness.Std.UserView.Decode
end
