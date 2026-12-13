/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarPairDecodeBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarPairMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairQuantity
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairAlignedCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdpswNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairIndexNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairQuantity
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
    IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- Stack, branch-target and memory outcomes for architectural GPR pair transfers. -/
structure GprPairBranchScope (context : State → Prop)
    (readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop)
    (signedBacking : BitVec 64 → AccessDescriptor → State → Prop) : Prop where
  bti : BranchBtiScope context
  bumpedBti : ∀ {form : Form} (s cut : State), cut.regs = (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s → TakenBtiEdge cut
  lse2 : ∀ s, context s → featureAt s.regs .FEAT_LSE2 = true
  stackEntry : ∀ {form : Form} (s t : State) (rn : BitVec 5), t.regs =
      (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s → LoadStackEntry rn
        (pairBaseState t)
  read : ∀ {form : Form} {t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (s : State), t.regs = (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    readBacking t va n acc → DataLoadAcc acc → acc.acctype = .AccessType_GPR →
    (acc.acqsc || acc.acqpc || acc.relsc) = false → (n = 8 ∨ n = 16) →
    (∃ value final, Mem_read__2 va n acc true false t = .ok value final) ∨
      ∃ final, Mem_read__2 va n acc true false t = .error (.User (.Error_ExceptionTaken ())) final
  write : ∀ {form : Form} {t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (s : State), t.regs = (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    writeBacking t va n acc → StoreAcc acc → acc.acctype = .AccessType_GPR →
    ∀ value : BitVec (n * 8), (n = 8 ∨ n = 16) →
    (∃ final, Mem_set__2 va n acc true false value t = .ok () final) ∨
      ∃ final, Mem_set__2 va n acc true false value t = .error (.User (.Error_ExceptionTaken ()))
          final
  signedRead : ∀ {form : Form} {t : State} {va : BitVec 64} {acc : AccessDescriptor}
    (s : State), t.regs = (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    signedBacking va acc t → acc.acctype = .AccessType_GPR → DataLoadAcc acc →
    (acc.acqsc || acc.acqpc || acc.relsc) = false → SignedPairReadReady va acc t

theorem pairTransfer_regs (s : State) (rn : BitVec 5) :
    (if rn.toNat = 31 then spCheckState (pairBaseState s) else pairBaseState s).regs = s.regs := by
  split
  · exact pairSpState_regs s
  · exact pairBaseState_regs s

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {signedBacking : BitVec 64 → AccessDescriptor → State → Prop}

open Forms.LoadStore.LdpOffset in
theorem ldpOffset_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : let cut := ldpEntryState x s
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := ldpEntryState x s
  have cutRegs : cut.regs = (loadDecodeState form [] s).regs := by
    unfold cut ldpEntryState
    split
    · exact IsaWitness.Std.Regime.bump_regs _ _
    · rfl
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpOffset_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn cutRegs ready step.off encoding matched) ?_ ?_
  · dsimp only
    intro ordinary
    unfold PairLoadReady
    dsimp only
    intro spOK
    let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
    have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
    have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
    have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
    exact configuration.read s regs ready step.off encoding matched (backing ordinary spOK) data gpr
        rfl
      (by unfold dsz; split <;> decide)
  · exact configuration.bumpedBti s cut cutRegs ready step.off encoding matched


open Forms.LoadStore.StpOffset in
theorem stpOffset_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := loadDecodeState form [] s
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 baseRead)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := loadDecodeState form [] s
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpOffset_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn rfl ready step.off encoding matched) ?_
    (configuration.bti [] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  unfold PairStoreReady
  dsimp only
  intro spOK
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 baseRead
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = cut.regs :=
    (frame_bigEndState sampled).1.trans (pairTransfer_regs cut x.Rn)
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) :=
    ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.write s regs ready step.off encoding matched (scope ordinary spOK) acc gpr _
    (by unfold dsz; split <;> decide)


open Forms.LoadStore.LdpPost in
theorem ldpPost_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let early := indexedEodState 1208 (ovWB x) before
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) before
  have cutRegs := pairIndexLoadEntry_regs (ovWB x) (ovLDP x) before
  have earlyRegs := indexedEodState_regs 1208 (ovWB x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpPost_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn cutRegs ready step.off encoding matched) ?_
    (configuration.bumpedBti s early earlyRegs ready step.off encoding matched)
    (configuration.bumpedBti s cut cutRegs ready step.off encoding matched)
  dsimp only
  intro ordinary
  unfold PairIndexLoadReady
  dsimp only
  intro spOK
  let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
  have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.read s regs ready step.off encoding matched (scope ordinary spOK) data gpr rfl
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.StpPre in
theorem stpPre_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) before
  have cutRegs := indexedEodState_regs 1209 (ovST x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpPre_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn cutRegs ready step.off encoding matched) ?_
    (configuration.bumpedBti s cut cutRegs ready step.off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  unfold PairIndexStoreReady
  dsimp only
  intro spOK value
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead)
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = before.regs :=
    (frame_bigEndState sampled).1.trans
      ((pairStoreDataState_regs x.Rn x.Rt x.Rt2 rtU baseRead).trans
       ((pairTransfer_regs cut x.Rn).trans cutRegs))
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) :=
    ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.write s regs ready step.off encoding matched (scope rtU ordinary spOK) acc gpr
      value
    (by unfold dsz; split <;> decide)
open Forms.LoadStore.LdpPre in
theorem ldpPre_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let early := indexedEodState 1208 (ovWB x) before
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) before
  have cutRegs := pairIndexLoadEntry_regs (ovWB x) (ovLDP x) before
  have earlyRegs := indexedEodState_regs 1208 (ovWB x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpPre_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn cutRegs ready step.off encoding matched) ?_
    (configuration.bumpedBti s early earlyRegs ready step.off encoding matched)
    (configuration.bumpedBti s cut cutRegs ready step.off encoding matched)
  dsimp only
  intro ordinary
  unfold PairIndexLoadReady
  dsimp only
  intro spOK
  let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
  have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.read s regs ready step.off encoding matched (scope ordinary spOK) data gpr rfl
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.StpPost in
theorem stpPost_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite base (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) before
  have cutRegs := indexedEodState_regs 1209 (ovST x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpPost_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn cutRegs ready step.off encoding matched) ?_
    (configuration.bumpedBti s cut cutRegs ready step.off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  unfold PairIndexStoreReady
  dsimp only
  intro spOK value
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead)
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = before.regs :=
    (frame_bigEndState sampled).1.trans
      ((pairStoreDataState_regs x.Rn x.Rt x.Rt2 rtU baseRead).trans
       ((pairTransfer_regs cut x.Rn).trans cutRegs))
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) :=
    ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.write s regs ready step.off encoding matched (scope rtU ordinary spOK) acc gpr
      value
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.LdpswOffset in
theorem ldpswOffset_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) (x : Fields)
        (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := ldpswEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ base before, SimdMemoryAddress x.Rn (pairBaseState cut) base before →
        signedBacking (base + offset x) (pairLoadAccess (tc x) cut) before) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := ldpswEntryState x s
  have regs : cut.regs = (loadDecodeState form [] s).regs := by
    unfold cut ldpswEntryState
    split <;> rfl
  have cutState : cut = BtiStep.bumpsState (if ovLDP x then [1197] else [])
      {s with regs := Register.SEE.set form.seeIndex s.regs} := by
    unfold cut ldpswEntryState loadDecodeState
    split <;> rfl
  have bti : TakenBtiEdge cut := by
    rw [cutState]
    exact configuration.bti (if ovLDP x then [1197] else []) s ready step.off encoding matched
  refine ldpswOffset_btt x s ready step
      (configuration.stackEntry s cut x.Rn regs ready step.off encoding matched) ?_ bti
  dsimp only
  intro ordinary base before selected
  have regsBefore := (selected.regs.trans (pairBaseState_regs cut)).trans regs
  exact configuration.signedRead s regsBefore ready step.off encoding matched
    (backing ordinary base before selected) rfl ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl


@[expose] def indexedPairBranchForms
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.LoadStore.LdpPost.form Forms.LoadStore.LdpPost.encode _
      (fun real _ x s ready step latch configured backing =>
      ldpPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StpPre.form Forms.LoadStore.StpPre.encode _
      (fun real _ x s ready step latch configured backing =>
      stpPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdpPre.form Forms.LoadStore.LdpPre.encode _
      (fun real _ x s ready step latch configured backing =>
      ldpPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StpPost.form Forms.LoadStore.StpPost.encode _
      (fun real _ x s ready step latch configured backing =>
      stpPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdpswOffset.form Forms.LoadStore.LdpswOffset.encode _
      (fun real _ x s ready step latch configured backing =>
      ldpswOffset_branch_btt (real := real) configuration x s ready step latch configured backing)
]

@[expose] def offsetPairBranchForms
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.LoadStore.LdpOffset.form Forms.LoadStore.LdpOffset.encode
    (fun x s => let cut := ldpEntryState x s
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + Forms.LoadStore.LdpOffset.offset x)
            (pbytes2 (Forms.LoadStore.LdpOffset.dsz x))
                (pairLoadAccess (Forms.LoadStore.LdpOffset.tc x) cut))
    (fun real _ x s ready step latch configured backing =>
      ldpOffset_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StpOffset.form Forms.LoadStore.StpOffset.encode
    (fun x s => let cut := loadDecodeState Forms.LoadStore.StpOffset.form [] s
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 baseRead)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + Forms.LoadStore.StpOffset.offset x)
            (pbytes2 (Forms.LoadStore.StpOffset.dsz x))
                (pairStoreAccess (Forms.LoadStore.StpOffset.tc x) cut))
    (fun real _ x s ready step latch configured backing =>
      stpOffset_branch_btt (real := real) configuration x s ready step latch configured backing)
]

end IsaWitness.Std.UserView.Decode
end
