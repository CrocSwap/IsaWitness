/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexedBranchBtt

public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- Scalar immediate memory rows with pre- and post-indexed addressing. -/
@[expose] def indexedMemoryBranchForms {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    (configuration : IndexedMemoryBranchScope context readBacking writeBacking) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.LoadStore.LdrImmPost.form Forms.LoadStore.LdrImmPost.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrImmPost.overlap x) (loadDecodeState Forms.LoadStore.LdrImmPost.form [4465, 4466, 4467] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (Forms.LoadStore.LdrImmPost.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrImmPre.form Forms.LoadStore.LdrImmPre.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrImmPre.overlap x) (loadDecodeState Forms.LoadStore.LdrImmPre.form [4468, 4469, 4470] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + Forms.LoadStore.LdrImmPre.offset x)
            (dbytes (Forms.LoadStore.LdrImmPre.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrbImmPost.form Forms.LoadStore.LdrbImmPost.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrbImmPost.overlap x) (loadDecodeState Forms.LoadStore.LdrbImmPost.form [4474, 4475, 4476] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (Forms.LoadStore.LdrbImmPost.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrbPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrbImmPre.form Forms.LoadStore.LdrbImmPre.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrbImmPre.overlap x) (loadDecodeState Forms.LoadStore.LdrbImmPre.form [4477, 4478, 4479] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + Forms.LoadStore.LdrbImmPre.offset x)
            (dbytes (Forms.LoadStore.LdrbImmPre.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrbPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrImmPost.form Forms.LoadStore.StrImmPost.encode
    (fun x s => ∀ (rtU : Bool), let cut := indexedEodState 1209 (Forms.LoadStore.StrImmPost.overlap x) (loadDecodeState Forms.LoadStore.StrImmPost.form [4519, 4520, 4521] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite base (dbytes (Forms.LoadStore.StrImmPost.dsz x))
          (storeAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      strPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrImmPre.form Forms.LoadStore.StrImmPre.encode
    (fun x s => ∀ (rtU : Bool), let cut := indexedEodState 1209 (Forms.LoadStore.StrImmPre.overlap x) (loadDecodeState Forms.LoadStore.StrImmPre.form [4522, 4523, 4524] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + Forms.LoadStore.StrImmPre.offset x)
            (dbytes (Forms.LoadStore.StrImmPre.dsz x))
          (storeAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      strPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrbImmPost.form Forms.LoadStore.StrbImmPost.encode
    (fun x s => ∀ (rtU : Bool), let cut := indexedEodState 1209 (Forms.LoadStore.StrbImmPost.overlap x) (loadDecodeState Forms.LoadStore.StrbImmPost.form [4528, 4529, 4530] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite base (dbytes (Forms.LoadStore.StrbImmPost.dsz x))
          (storeAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      strbPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrbImmPre.form Forms.LoadStore.StrbImmPre.encode
    (fun x s => ∀ (rtU : Bool), let cut := indexedEodState 1209 (Forms.LoadStore.StrbImmPre.overlap x) (loadDecodeState Forms.LoadStore.StrbImmPre.form [4531, 4532, 4533] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + Forms.LoadStore.StrbImmPre.offset x)
            (dbytes (Forms.LoadStore.StrbImmPre.dsz x))
          (storeAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      strbPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrhImmPost.form Forms.LoadStore.LdrhImmPost.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrhImmPost.overlap x) (loadDecodeState Forms.LoadStore.LdrhImmPost.form [4483, 4484, 4485] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (Forms.LoadStore.LdrhImmPost.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrhPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrhImmPre.form Forms.LoadStore.LdrhImmPre.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrhImmPre.overlap x) (loadDecodeState Forms.LoadStore.LdrhImmPre.form [4486, 4487, 4488] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + Forms.LoadStore.LdrhImmPre.offset x)
            (dbytes (Forms.LoadStore.LdrhImmPre.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrhPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrsbImmPost.form Forms.LoadStore.LdrsbImmPost.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrsbImmPost.overlap x) (loadDecodeState Forms.LoadStore.LdrsbImmPost.form [4492, 4493, 4494] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (Forms.LoadStore.LdrsbImmPost.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrsbPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrsbImmPre.form Forms.LoadStore.LdrsbImmPre.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrsbImmPre.overlap x) (loadDecodeState Forms.LoadStore.LdrsbImmPre.form [4495, 4496, 4497] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + Forms.LoadStore.LdrsbImmPre.offset x)
            (dbytes (Forms.LoadStore.LdrsbImmPre.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrsbPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrshImmPost.form Forms.LoadStore.LdrshImmPost.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrshImmPost.overlap x) (loadDecodeState Forms.LoadStore.LdrshImmPost.form [4501, 4502, 4503] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (Forms.LoadStore.LdrshImmPost.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrshPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrswImmPost.form Forms.LoadStore.LdrswImmPost.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrswImmPost.overlap x) (loadDecodeState Forms.LoadStore.LdrswImmPost.form [4510, 4511, 4512] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (dbytes (Forms.LoadStore.LdrswImmPost.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrswPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrswImmPre.form Forms.LoadStore.LdrswImmPre.encode
    (fun x s => let cut := indexedEodState 1208 (Forms.LoadStore.LdrswImmPre.overlap x) (loadDecodeState Forms.LoadStore.LdrswImmPre.form [4513, 4514, 4515] s)
      let atBase := loadBaseState 4463 4464 cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + Forms.LoadStore.LdrswImmPre.offset x)
            (dbytes (Forms.LoadStore.LdrswImmPre.dsz x))
          (loadAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      ldrswPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrhImmPost.form Forms.LoadStore.StrhImmPost.encode
    (fun x s => ∀ (rtU : Bool), let cut := indexedEodState 1209 (Forms.LoadStore.StrhImmPost.overlap x) (loadDecodeState Forms.LoadStore.StrhImmPost.form [4537, 4538, 4539] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite base (dbytes (Forms.LoadStore.StrhImmPost.dsz x))
          (storeAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      strhPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrhImmPre.form Forms.LoadStore.StrhImmPre.encode
    (fun x s => ∀ (rtU : Bool), let cut := indexedEodState 1209 (Forms.LoadStore.StrhImmPre.overlap x) (loadDecodeState Forms.LoadStore.StrhImmPre.form [4540, 4541, 4542] s)
      let atBase := loadBaseState 4463 4464 cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := if rtU then bumpState 6 baseRead else baseRead
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + Forms.LoadStore.StrhImmPre.offset x)
            (dbytes (Forms.LoadStore.StrhImmPre.dsz x))
          (storeAccess 4463 4464 true cut))
    (fun real _ x s ready step latch configured backing =>
      strhPre_branch_btt (real := real) configuration x s ready step latch configured backing)
]

end IsaWitness.Std.UserView.Decode
end
