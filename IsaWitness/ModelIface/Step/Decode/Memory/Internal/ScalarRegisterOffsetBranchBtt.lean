/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarRegisterOffsetBtt

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.RegisterOffsetNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Defs.ScalarMemoryBranchScope
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.AddSubExtend (extendSites kind)
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}

open Forms.LoadStore.LdrReg in
theorem ldrReg_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4548, 4549, 4550] else []
  let execSites := sites ++ extendSites
  refine ldrReg_btt x s ready step ?_ ?_ (configuration.bti sites s ready step.off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready step.off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready step.off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.LdrbReg in
theorem ldrbReg_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4551, 4552, 4553] else []
  let execSites := sites ++ extendSites
  refine ldrbReg_btt x s ready step ?_ ?_
      (configuration.bti sites s ready step.off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready step.off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready step.off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.LdrhReg in
theorem ldrhReg_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4554, 4555, 4556] else []
  let execSites := sites ++ extendSites
  refine ldrhReg_btt x s ready step ?_ ?_
      (configuration.bti sites s ready step.off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready step.off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready step.off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.LdrsbReg in
theorem ldrsbReg_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4557, 4558, 4559] else []
  let execSites := sites ++ extendSites
  refine ldrsbReg_btt x s ready step ?_ ?_
      (configuration.bti sites s ready step.off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready step.off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready step.off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.LdrshReg in
theorem ldrshReg_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4560, 4561, 4562] else []
  let execSites := sites ++ extendSites
  refine ldrshReg_btt x s ready step ?_ ?_
      (configuration.bti sites s ready step.off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready step.off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready step.off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.LdrswReg in
theorem ldrswReg_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4563, 4564, 4565] else []
  let execSites := sites ++ extendSites
  refine ldrswReg_btt x s ready step ?_ ?_
      (configuration.bti sites s ready step.off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready step.off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
    exact configuration.loadRead execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready step.off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.StrReg in
theorem strReg_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4569, 4570, 4571] else []
  let execSites := sites ++ extendSites
  refine strReg_btt x s ready step ?_ ?_ (configuration.bti sites s ready step.off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready step.off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
    exact configuration.storeWrite execSites s 4546 4547 true x.Rn x.Rt (dsz x)
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready step.off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.StrbReg in
theorem strbReg_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4572, 4573, 4574] else []
  let execSites := sites ++ extendSites
  refine strbReg_btt x s ready step ?_ ?_
      (configuration.bti sites s ready step.off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready step.off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
    exact configuration.storeWrite execSites s 4546 4547 true x.Rn x.Rt (dsz x)
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready step.off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)


open Forms.LoadStore.StrhReg in
theorem strhReg_branch_btt {real : Type} [SailReal real]
    (configuration : ScalarMemoryBranchScope context readBacking writeBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4575, 4576, 4577] else []
  let execSites := sites ++ extendSites
  refine strhReg_btt x s ready step ?_ ?_
      (configuration.bti sites s ready step.off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact configuration.stackEntry execSites s 4546 4547 x.Rn ready step.off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
    exact configuration.storeWrite execSites s 4546 4547 true x.Rn x.Rt (dsz x)
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready step.off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

end IsaWitness.Std.UserView.Decode
end
