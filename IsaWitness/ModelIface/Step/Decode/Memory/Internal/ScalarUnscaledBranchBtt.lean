/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarUnscaledMemoryBtt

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

open Forms.LoadStore.Ldur in
theorem ldur_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : let decoded := loadDecodeState form [4616, 4617, 4618] s
      let atBase := loadBaseState 4614 4615 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
            (loadAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldur_btt x s ready step
    (configuration.stackEntry [4616, 4617, 4618] s 4614 4615 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4616, 4617, 4618] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4616, 4617, 4618] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; split <;> decide)
    ready step.off encoding matched (backing ordinary)

open Forms.LoadStore.Ldurb in
theorem ldurb_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4619, 4620, 4621] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldurb_btt x s ready step
    (configuration.stackEntry [4619, 4620, 4621] s 4614 4615 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4619, 4620, 4621] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4619, 4620, 4621] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched
        (scope ordinary)


open Forms.LoadStore.Ldurh in
theorem ldurh_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4622, 4623, 4624] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldurh_btt x s ready step
    (configuration.stackEntry [4622, 4623, 4624] s 4614 4615 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4622, 4623, 4624] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4622, 4623, 4624] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched
        (scope ordinary)


open Forms.LoadStore.Ldursh in
theorem ldursh_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4628, 4629, 4630] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldursh_btt x s ready step
    (configuration.stackEntry [4628, 4629, 4630] s 4614 4615 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4628, 4629, 4630] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4628, 4629, 4630] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched
        (scope ordinary)


open Forms.LoadStore.Ldursw in
theorem ldursw_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4631, 4632, 4633] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldursw_btt x s ready step
    (configuration.stackEntry [4631, 4632, 4633] s 4614 4615 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4631, 4632, 4633] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4631, 4632, 4633] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched
        (scope ordinary)


open Forms.LoadStore.Sturb in
theorem sturb_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4640, 4641, 4642] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + offset x) (dbytes (dsz x))
            (storeAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine sturb_btt x s ready step
    (configuration.stackEntry [4640, 4641, 4642] s 4614 4615 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4640, 4641, 4642] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4640, 4641, 4642] s 4614 4615 (tc x) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched (scope ordinary)


open Forms.LoadStore.Sturh in
theorem sturh_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4643, 4644, 4645] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + offset x) (dbytes (dsz x))
            (storeAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine sturh_btt x s ready step
    (configuration.stackEntry [4643, 4644, 4645] s 4614 4615 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4643, 4644, 4645] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4643, 4644, 4645] s 4614 4615 (tc x) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready step.off encoding matched (scope ordinary)

open Forms.LoadStore.Stur in
theorem stur_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4637, 4638, 4639] s
      let atBase := loadBaseState 4614 4615 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) decoded)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine stur_btt x s ready step
    (configuration.stackEntry [4637, 4638, 4639] s 4614 4615 x.Rn ready step.off encoding matched)
    ?_ (configuration.bti [4637, 4638, 4639] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4637, 4638, 4639] s 4614 4615 (tc x) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; split <;> decide) ready step.off encoding matched
        (scope ordinary)

end IsaWitness.Std.UserView.Decode
end
