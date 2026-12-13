/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Defs.ScalarMemoryBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.RegisterOffsetNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarOffsetNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubExtend (extendSites kind)
open IsaWitness.Std.Forms.AddSubShift (rd64)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}

open Forms.LoadStore.LdrhImmU in
private theorem ldrhImmU_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : let decoded := loadDecodeState form [4489, 4490, 4491] s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrhImmU_noME x s ready off
    (configuration.stackEntry [4489, 4490, 4491] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4489, 4490, 4491] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4489, 4490, 4491] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched
        (backing ordinary)


open Forms.LoadStore.LdrImmU in
private theorem ldrImmU_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : let decoded := ldrDecodeState s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrImmU_noME x s ready off
    (configuration.stackEntry [4471, 4472, 4473] s 4463 4464 x.Rn ready off encoding matched)
    ?_ ?_
  · dsimp only
    intro ordinary
    exact configuration.loadRead [4471, 4472, 4473] s 4463 4464 (x.Rn.toNat != 31) x.Rn
      (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; split <;> decide)
      ready off encoding matched (backing ordinary)
  · dsimp only
    intro _ _
    exact configuration.branchTargetTaken [4471, 4472, 4473] s ready off encoding matched


open Forms.LoadStore.LdrbImmU in
private theorem ldrbImmU_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4480, 4481, 4482] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrbImmU_noME x s ready off
    (configuration.stackEntry [4480, 4481, 4482] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4480, 4481, 4482] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4480, 4481, 4482] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched
        (scope ordinary)


open Forms.LoadStore.LdrsbImmU in
private theorem ldrsbImmU_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4498, 4499, 4500] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrsbImmU_noME x s ready off
    (configuration.stackEntry [4498, 4499, 4500] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4498, 4499, 4500] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4498, 4499, 4500] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched
        (scope ordinary)


open Forms.LoadStore.LdrshImmU in
private theorem ldrshImmU_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4507, 4508, 4509] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrshImmU_noME x s ready off
    (configuration.stackEntry [4507, 4508, 4509] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4507, 4508, 4509] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4507, 4508, 4509] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched
        (scope ordinary)


open Forms.LoadStore.LdrswImmU in
private theorem ldrswImmU_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4516, 4517, 4518] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrswImmU_noME x s ready off
    (configuration.stackEntry [4516, 4517, 4518] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4516, 4517, 4518] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4516, 4517, 4518] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched
        (scope ordinary)


open Forms.LoadStore.StrbImmU in
private theorem strbImmU_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4534, 4535, 4536] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + offset x) (dbytes (dsz x))
            (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine strbImmU_noME x s ready off
    (configuration.stackEntry [4534, 4535, 4536] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4534, 4535, 4536] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4534, 4535, 4536] s 4463 4464 (x.Rn.toNat != 31) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)


open Forms.LoadStore.StrhImmU in
private theorem strhImmU_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4543, 4544, 4545] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + offset x) (dbytes (dsz x))
            (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine strhImmU_noME x s ready off
    (configuration.stackEntry [4543, 4544, 4545] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4543, 4544, 4545] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4543, 4544, 4545] s 4463 4464 (x.Rn.toNat != 31) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)


open Forms.LoadStore.StrImmU in
private theorem strImmU_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4525, 4526, 4527] s
      let atBase := loadBaseState 4463 4464 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine strImmU_noME x s ready off
    (configuration.stackEntry [4525, 4526, 4527] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4525, 4526, 4527] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4525, 4526, 4527] s 4463 4464 (x.Rn.toNat != 31) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; split <;> decide) ready off encoding matched (scope ordinary)



open Forms.LoadStore.Ldur in
private theorem ldur_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : let decoded := loadDecodeState form [4616, 4617, 4618] s
      let atBase := loadBaseState 4614 4615 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (dbytes (dsz x))
            (loadAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldur_noME x s ready off
    (configuration.stackEntry [4616, 4617, 4618] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4616, 4617, 4618] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4616, 4617, 4618] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; split <;> decide)
    ready off encoding matched (backing ordinary)

open Forms.LoadStore.Ldurb in
private theorem ldurb_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4619, 4620, 4621] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldurb_noME x s ready off
    (configuration.stackEntry [4619, 4620, 4621] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4619, 4620, 4621] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4619, 4620, 4621] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched
        (scope ordinary)


open Forms.LoadStore.Ldurh in
private theorem ldurh_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4622, 4623, 4624] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldurh_noME x s ready off
    (configuration.stackEntry [4622, 4623, 4624] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4622, 4623, 4624] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4622, 4623, 4624] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched
        (scope ordinary)


open Forms.LoadStore.Ldursh in
private theorem ldursh_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4628, 4629, 4630] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldursh_noME x s ready off
    (configuration.stackEntry [4628, 4629, 4630] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4628, 4629, 4630] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4628, 4629, 4630] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched
        (scope ordinary)


open Forms.LoadStore.Ldursw in
private theorem ldursw_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4631, 4632, 4633] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + offset x) (dbytes (dsz x))
            (loadAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldursw_noME x s ready off
    (configuration.stackEntry [4631, 4632, 4633] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4631, 4632, 4633] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.loadRead [4631, 4632, 4633] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched
        (scope ordinary)


open Forms.LoadStore.Sturb in
private theorem sturb_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4640, 4641, 4642] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + offset x) (dbytes (dsz x))
            (storeAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine sturb_noME x s ready off
    (configuration.stackEntry [4640, 4641, 4642] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4640, 4641, 4642] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4640, 4641, 4642] s 4614 4615 (tc x) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)


open Forms.LoadStore.Sturh in
private theorem sturh_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4643, 4644, 4645] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + offset x) (dbytes (dsz x))
            (storeAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine sturh_noME x s ready off
    (configuration.stackEntry [4643, 4644, 4645] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4643, 4644, 4645] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4643, 4644, 4645] s 4614 4615 (tc x) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.Stur in
private theorem stur_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let decoded := loadDecodeState form [4637, 4638, 4639] s
      let atBase := loadBaseState 4614 4615 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine stur_noME x s ready off
    (configuration.stackEntry [4637, 4638, 4639] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (configuration.bti [4637, 4638, 4639] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact configuration.storeWrite [4637, 4638, 4639] s 4614 4615 (tc x) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; split <;> decide) ready off encoding matched (scope ordinary)


open Forms.LoadStore.LdrReg in
private theorem ldrReg_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4548, 4549, 4550] else []
  let execSites := sites ++ extendSites
  refine ldrReg_noME x s ready off ?_ ?_ (configuration.bti sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.LdrbReg in
private theorem ldrbReg_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4551, 4552, 4553] else []
  let execSites := sites ++ extendSites
  refine ldrbReg_noME x s ready off ?_ ?_ (configuration.bti sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.LdrhReg in
private theorem ldrhReg_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4554, 4555, 4556] else []
  let execSites := sites ++ extendSites
  refine ldrhReg_noME x s ready off ?_ ?_ (configuration.bti sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.LdrsbReg in
private theorem ldrsbReg_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4557, 4558, 4559] else []
  let execSites := sites ++ extendSites
  refine ldrsbReg_noME x s ready off ?_ ?_ (configuration.bti sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.LdrshReg in
private theorem ldrshReg_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4560, 4561, 4562] else []
  let execSites := sites ++ extendSites
  refine ldrshReg_noME x s ready off ?_ ?_ (configuration.bti sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.LdrswReg in
private theorem ldrswReg_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4563, 4564, 4565] else []
  let execSites := sites ++ extendSites
  refine ldrswReg_noME x s ready off ?_ ?_ (configuration.bti sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.StrReg in
private theorem strReg_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4569, 4570, 4571] else []
  let execSites := sites ++ extendSites
  refine strReg_noME x s ready off ?_ ?_ (configuration.bti sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
    exact configuration.storeWrite execSites s 4546 4547 true x.Rn x.Rt (dsz x)
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.StrbReg in
private theorem strbReg_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4572, 4573, 4574] else []
  let execSites := sites ++ extendSites
  refine strbReg_noME x s ready off ?_ ?_ (configuration.bti sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
    exact configuration.storeWrite execSites s 4546 4547 true x.Rn x.Rt (dsz x)
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.StrhReg in
private theorem strhReg_branch_noME {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4575, 4576, 4577] else []
  let execSites := sites ++ extendSites
  refine strhReg_noME x s ready off ?_ ?_ (configuration.bti sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
    exact configuration.storeWrite execSites s 4546 4547 true x.Rn x.Rt (dsz x)
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

theorem scalarMemoryForms_noModelError
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking) :
    ∀ row ∈ scalarMemoryBranchForms configuration, row.NoModelError := by
  unfold scalarMemoryBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrReg_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrbReg_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrhReg_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrsbReg_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrshReg_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrswReg_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strReg_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strbReg_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strhReg_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldur_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldurb_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldurh_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldursh_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldursw_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact sturb_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact sturh_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stur_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrhImmU_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrImmU_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrbImmU_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrsbImmU_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrshImmU_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrswImmU_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strbImmU_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strhImmU_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strImmU_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
