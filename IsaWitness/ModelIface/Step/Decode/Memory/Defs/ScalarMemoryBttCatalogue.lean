/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarImmediateBranchBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarUnscaledBranchBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarRegisterOffsetBranchBtt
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

/-- Scalar load and store rows with immediate or register offsets. -/
@[expose] def scalarMemoryBranchForms {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.LoadStore.LdrReg.form Forms.LoadStore.LdrReg.encode
    (fun x s => let cut := regOffsetDecodeState Forms.LoadStore.LdrReg.form (x.opt.getLsbD 1) [4548, 4549, 4550] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead
            (base + regOffsetValue x.Rm (Forms.AddSubExtend.kind x.opt)
             (Forms.LoadStore.LdrReg.shiftOf x) cut)
          (dbytes (Forms.LoadStore.LdrReg.dsz x)) (loadAccess 4546 4547 true decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrReg_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrbReg.form Forms.LoadStore.LdrbReg.encode
    (fun x s => let cut := regOffsetDecodeState Forms.LoadStore.LdrbReg.form (x.opt.getLsbD 1) [4551, 4552, 4553] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead
            (base + regOffsetValue x.Rm (Forms.AddSubExtend.kind x.opt)
             (Forms.LoadStore.LdrbReg.shiftOf x) cut)
          (dbytes (Forms.LoadStore.LdrbReg.dsz x)) (loadAccess 4546 4547 true decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrbReg_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrhReg.form Forms.LoadStore.LdrhReg.encode
    (fun x s => let cut := regOffsetDecodeState Forms.LoadStore.LdrhReg.form (x.opt.getLsbD 1) [4554, 4555, 4556] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead
            (base + regOffsetValue x.Rm (Forms.AddSubExtend.kind x.opt)
             (Forms.LoadStore.LdrhReg.shiftOf x) cut)
          (dbytes (Forms.LoadStore.LdrhReg.dsz x)) (loadAccess 4546 4547 true decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrhReg_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrsbReg.form Forms.LoadStore.LdrsbReg.encode
    (fun x s => let cut := regOffsetDecodeState Forms.LoadStore.LdrsbReg.form (x.opt.getLsbD 1) [4557, 4558, 4559] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead
            (base + regOffsetValue x.Rm (Forms.AddSubExtend.kind x.opt)
             (Forms.LoadStore.LdrsbReg.shiftOf x) cut)
          (dbytes (Forms.LoadStore.LdrsbReg.dsz x)) (loadAccess 4546 4547 true decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrsbReg_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrshReg.form Forms.LoadStore.LdrshReg.encode
    (fun x s => let cut := regOffsetDecodeState Forms.LoadStore.LdrshReg.form (x.opt.getLsbD 1) [4560, 4561, 4562] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead
            (base + regOffsetValue x.Rm (Forms.AddSubExtend.kind x.opt)
             (Forms.LoadStore.LdrshReg.shiftOf x) cut)
          (dbytes (Forms.LoadStore.LdrshReg.dsz x)) (loadAccess 4546 4547 true decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrshReg_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrswReg.form Forms.LoadStore.LdrswReg.encode
    (fun x s => let cut := regOffsetDecodeState Forms.LoadStore.LdrswReg.form (x.opt.getLsbD 1) [4563, 4564, 4565] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead
            (base + regOffsetValue x.Rm (Forms.AddSubExtend.kind x.opt)
             (Forms.LoadStore.LdrswReg.shiftOf x) cut)
          (dbytes (Forms.LoadStore.LdrswReg.dsz x)) (loadAccess 4546 4547 true decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrswReg_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrReg.form Forms.LoadStore.StrReg.encode
    (fun x s => let cut := regOffsetDecodeState Forms.LoadStore.StrReg.form (x.opt.getLsbD 1) [4569, 4570, 4571] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atRead
            (base + regOffsetValue x.Rm (Forms.AddSubExtend.kind x.opt)
             (Forms.LoadStore.StrReg.shiftOf x) cut)
          (dbytes (Forms.LoadStore.StrReg.dsz x)) (storeAccess 4546 4547 true decoded))
    (fun real _ x s ready step latch configured backing =>
      strReg_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrbReg.form Forms.LoadStore.StrbReg.encode
    (fun x s => let cut := regOffsetDecodeState Forms.LoadStore.StrbReg.form (x.opt.getLsbD 1) [4572, 4573, 4574] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atRead
            (base + regOffsetValue x.Rm (Forms.AddSubExtend.kind x.opt)
             (Forms.LoadStore.StrbReg.shiftOf x) cut)
          (dbytes (Forms.LoadStore.StrbReg.dsz x)) (storeAccess 4546 4547 true decoded))
    (fun real _ x s ready step latch configured backing =>
      strbReg_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrhReg.form Forms.LoadStore.StrhReg.encode
    (fun x s => let cut := regOffsetDecodeState Forms.LoadStore.StrhReg.form (x.opt.getLsbD 1) [4575, 4576, 4577] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atRead
            (base + regOffsetValue x.Rm (Forms.AddSubExtend.kind x.opt)
             (Forms.LoadStore.StrhReg.shiftOf x) cut)
          (dbytes (Forms.LoadStore.StrhReg.dsz x)) (storeAccess 4546 4547 true decoded))
    (fun real _ x s ready step latch configured backing =>
      strhReg_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Ldur.form Forms.LoadStore.Ldur.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.Ldur.form [4616, 4617, 4618] s
      let atBase := loadBaseState 4614 4615 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + Forms.LoadStore.Ldur.offset x)
            (dbytes (Forms.LoadStore.Ldur.dsz x))
                (loadAccess 4614 4615 (Forms.LoadStore.Ldur.tc x) decoded))
    (fun real _ x s ready step latch configured backing =>
      ldur_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Ldurb.form Forms.LoadStore.Ldurb.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.Ldurb.form [4619, 4620, 4621] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + Forms.LoadStore.Ldurb.offset x)
            (dbytes (Forms.LoadStore.Ldurb.dsz x))
                (loadAccess 4614 4615 (Forms.LoadStore.Ldurb.tc x) decoded))
    (fun real _ x s ready step latch configured backing =>
      ldurb_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Ldurh.form Forms.LoadStore.Ldurh.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.Ldurh.form [4622, 4623, 4624] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + Forms.LoadStore.Ldurh.offset x)
            (dbytes (Forms.LoadStore.Ldurh.dsz x))
                (loadAccess 4614 4615 (Forms.LoadStore.Ldurh.tc x) decoded))
    (fun real _ x s ready step latch configured backing =>
      ldurh_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Ldursh.form Forms.LoadStore.Ldursh.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.Ldursh.form [4628, 4629, 4630] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + Forms.LoadStore.Ldursh.offset x)
            (dbytes (Forms.LoadStore.Ldursh.dsz x))
                (loadAccess 4614 4615 (Forms.LoadStore.Ldursh.tc x) decoded))
    (fun real _ x s ready step latch configured backing =>
      ldursh_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Ldursw.form Forms.LoadStore.Ldursw.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.Ldursw.form [4631, 4632, 4633] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + Forms.LoadStore.Ldursw.offset x)
            (dbytes (Forms.LoadStore.Ldursw.dsz x))
                (loadAccess 4614 4615 (Forms.LoadStore.Ldursw.tc x) decoded))
    (fun real _ x s ready step latch configured backing =>
      ldursw_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Sturb.form Forms.LoadStore.Sturb.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.Sturb.form [4640, 4641, 4642] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + Forms.LoadStore.Sturb.offset x)
            (dbytes (Forms.LoadStore.Sturb.dsz x))
                (storeAccess 4614 4615 (Forms.LoadStore.Sturb.tc x) decoded))
    (fun real _ x s ready step latch configured backing =>
      sturb_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Sturh.form Forms.LoadStore.Sturh.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.Sturh.form [4643, 4644, 4645] s
      let atBase := loadBaseState 4614 4615 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + Forms.LoadStore.Sturh.offset x)
            (dbytes (Forms.LoadStore.Sturh.dsz x))
                (storeAccess 4614 4615 (Forms.LoadStore.Sturh.tc x) decoded))
    (fun real _ x s ready step latch configured backing =>
      sturh_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Stur.form Forms.LoadStore.Stur.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.Stur.form [4637, 4638, 4639] s
      let atBase := loadBaseState 4614 4615 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + Forms.LoadStore.Stur.offset x)
            (dbytes (Forms.LoadStore.Stur.dsz x))
          (storeAccess 4614 4615 (Forms.LoadStore.Stur.tc x) decoded))
    (fun real _ x s ready step latch configured backing =>
      stur_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrhImmU.form Forms.LoadStore.LdrhImmU.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.LdrhImmU.form [4489, 4490, 4491] s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + Forms.LoadStore.LdrhImmU.offset x)
            (dbytes (Forms.LoadStore.LdrhImmU.dsz x)) (loadUAccess x.Rn decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrhImmU_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrImmU.form Forms.LoadStore.LdrImmU.encode
    (fun x s => let decoded := ldrDecodeState s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + Forms.LoadStore.LdrImmU.offset x)
            (dbytes (Forms.LoadStore.LdrImmU.dsz x)) (loadUAccess x.Rn decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrImmU_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrbImmU.form Forms.LoadStore.LdrbImmU.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.LdrbImmU.form [4480, 4481, 4482] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + Forms.LoadStore.LdrbImmU.offset x)
            (dbytes (Forms.LoadStore.LdrbImmU.dsz x))
                (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrbImmU_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrsbImmU.form Forms.LoadStore.LdrsbImmU.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.LdrsbImmU.form [4498, 4499, 4500] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + Forms.LoadStore.LdrsbImmU.offset x)
            (dbytes (Forms.LoadStore.LdrsbImmU.dsz x))
                (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrsbImmU_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrshImmU.form Forms.LoadStore.LdrshImmU.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.LdrshImmU.form [4507, 4508, 4509] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + Forms.LoadStore.LdrshImmU.offset x)
            (dbytes (Forms.LoadStore.LdrshImmU.dsz x))
                (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrshImmU_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdrswImmU.form Forms.LoadStore.LdrswImmU.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.LdrswImmU.form [4516, 4517, 4518] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atMemory (base + Forms.LoadStore.LdrswImmU.offset x)
            (dbytes (Forms.LoadStore.LdrswImmU.dsz x))
                (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (fun real _ x s ready step latch configured backing =>
      ldrswImmU_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrbImmU.form Forms.LoadStore.StrbImmU.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.StrbImmU.form [4534, 4535, 4536] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + Forms.LoadStore.StrbImmU.offset x)
            (dbytes (Forms.LoadStore.StrbImmU.dsz x))
                (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (fun real _ x s ready step latch configured backing =>
      strbImmU_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrhImmU.form Forms.LoadStore.StrhImmU.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.StrhImmU.form [4543, 4544, 4545] s
      let atBase := loadBaseState 4463 4464 decoded
      let atMemory := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atMemory.regs.SP_EL0 else rd64 x.Rn atMemory.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atMemory (base + Forms.LoadStore.StrhImmU.offset x)
            (dbytes (Forms.LoadStore.StrhImmU.dsz x))
                (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (fun real _ x s ready step latch configured backing =>
      strhImmU_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StrImmU.form Forms.LoadStore.StrImmU.encode
    (fun x s => let decoded := loadDecodeState Forms.LoadStore.StrImmU.form [4525, 4526, 4527] s
      let atBase := loadBaseState 4463 4464 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + Forms.LoadStore.StrImmU.offset x)
            (dbytes (Forms.LoadStore.StrImmU.dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (fun real _ x s ready step latch configured backing =>
      strImmU_branch_btt (real := real) configuration x s ready step latch configured backing)
]

end IsaWitness.Std.UserView.Decode
end
